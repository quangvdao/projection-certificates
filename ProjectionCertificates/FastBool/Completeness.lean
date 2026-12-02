/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.FastBool.Model
import ProjectionCertificates.FastBool.Params
import ProjectionCertificates.MultiStage.Compose.Moments

namespace ProjectionCertificates.FastBool

open MultiStage
open scoped ENNReal NNReal

/-- The `t`-th moment constant of one chain: `∏ᵢ (cᵢ / 2)_t` over the five stage widths. -/
noncomputable def chainMoment (t : ℕ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) ^ (5 * t) * ((chiSquareMoment 43 t : ℝ≥0∞) ^ 4 * chiSquareMoment 40 t)

theorem chainInt_momentBound {n : ℕ} (sh : ChainShape n) (t : ℕ) :
    MomentBound (chainInt sh) t (chainMoment t) := by
  have hs {f F : ℕ} (c : ℕ) :
      MomentBound (stage EntryLaw.ternary c : TableKernel f F c F) t
        ((1 / 2 : ℝ≥0∞) ^ t * chiSquareMoment c t) := by
    simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using
      (MomentBound.stage (f := f) (F := F) EntryLaw.ternary EntryLaw.ternary_symmetric
        EntryLaw.ternary_momentDominated c t)
  have hr₁ := MomentBound.ofFun (reshape sh.e₁) (fun _ => sqNorm_reshape) t
  have hr₂ := MomentBound.ofFun (reshape sh.e₂) (fun _ => sqNorm_reshape) t
  have hr₃ := MomentBound.ofFun (reshape sh.e₃) (fun _ => sqNorm_reshape) t
  have hr₄ := MomentBound.ofFun (reshape sh.e₄) (fun _ => sqNorm_reshape) t
  have hb := (hs (f := sh.f 0) 43).andThen hr₁ |>.andThen (hs 43) |>.andThen hr₂
    |>.andThen (hs 43) |>.andThen hr₃ |>.andThen (hs 43) |>.andThen hr₄ |>.andThen (hs 40)
  have hm : chainMoment t =
      ((1 / 2 : ℝ≥0∞) ^ t * chiSquareMoment 43 t) ^ 4 *
        ((1 / 2 : ℝ≥0∞) ^ t * chiSquareMoment 40 t) := by
    rw [chainMoment, Nat.mul_comm 5 t, pow_mul, pow_succ ((1 / 2 : ℝ≥0∞) ^ t) 4, mul_pow]
    ring
  simpa only [chainInt, hm, mul_one, pow_succ, pow_zero, one_mul] using hb

private theorem chain_reject_le {n : ℕ} (p C H t : ℕ) (sh : ChainShape n) (s : Fin n → ZMod p)
    (hs : centeredSqNorm s ≤ H) :
    eventProbability (chain p sh (srcTable sh s)) (fun y => C < sqNorm (MultiStage.ctr p y)) ≤
      chainMoment t * (H : ℝ≥0∞) ^ t / (C : ℝ≥0∞) ^ t := by
  have hmod := chain_modOf p sh (srcTable sh s)
  rw [ctr_srcTable] at hmod
  rw [hmod, eventProbability_map]
  calc
    _ ≤ eventProbability (chainInt sh (srcTable sh s)) (fun y => C < sqNorm y) := by
      apply eventProbability_mono_of_imp
      intro y hy
      change C < sqNorm (MultiStage.ctr p (MultiStage.ctr p y)) at hy
      rw [ctr_ctr] at hy
      exact hy.trans_le sqNorm_ctr_le
    _ ≤ chainMoment t * (sqNorm (srcTable sh s) : ℝ≥0∞) ^ t / (C : ℝ≥0∞) ^ t :=
      (chainInt_momentBound sh t).tail_le _ _
    _ ≤ _ := by
      rw [sqNorm_srcTable]
      apply ENNReal.div_le_div_right
      exact mul_le_mul_right (pow_le_pow_left' (by exact_mod_cast hs) t) _

theorem projection_reject_le {n : ℕ} (p C H t : ℕ) (sh : ChainShape n) (s : Fin n → ZMod p)
    (hs : centeredSqNorm s ≤ H) :
    eventProbability (projection p sh s) (fun y => ¬ Accept p C y) ≤
      4 * (chainMoment t * (H : ℝ≥0∞) ^ t / (C : ℝ≥0∞) ^ t) := by
  simp only [projection, Accept, not_forall, not_le]
  calc
    _ ≤ 4 * eventProbability (chain p sh (srcTable sh s))
        (fun y => C < sqNorm (MultiStage.ctr p y)) :=
      eventProbability_piPMF_exists_le _ _
    _ ≤ _ := mul_le_mul_right (chain_reject_le p C H t sh s hs) _

open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``chainInt_momentBound, ``projection_reject_le] do
    for ax in ← collectAxioms decl do
      unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"

end ProjectionCertificates.FastBool
