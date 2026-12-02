/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.Certificates.Families.FastBool.Seg58
import ProjectionCertificates.FastBool.Completeness
import ProjectionCertificates.FastBool.Soundness

/-!
# FastBool projection guarantees

For both FastBool moduli and source lengths `2 ^ k` with `20 ≤ k ∧ k ≤ 34`, the ideal
projection with independent, identically distributed ternary entries has false acceptance
probability at most `2⁻¹ ^ 136` when the centered squared source norm is at least `Q0 k`
and the stage fan-ins meet their bounds. Its honest rejection probability is at most
`2⁻¹ ^ 40` when the centered squared source norm is at most `2 ^ k`. The integer and real
lift inequalities hold for the same parameter range.
-/

namespace ProjectionCertificates.FastBool

open MultiStage
open scoped ENNReal NNReal

private theorem tau_decreases (k : ℕ) (i : Fin 5) :
    2 * (tau k i.succ - 1) < tau k i.castSucc := by
  fin_cases i <;> norm_num [tau, ← Nat.mul_assoc]

private theorem lt_final_tau {k z : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (hz : z ^ 2 ≤ cap k) :
    z < tau k 5 := by
  have hlt : z < sqrtCap k + 1 := by
    by_contra! h
    exact ((hz.trans_lt (sqrtCap_spec hk).2).not_ge) (Nat.pow_le_pow_left h 2)
  simpa [tau] using hlt

private theorem cap_lt_Q0_mul_eta {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    (cap k : ℚ≥0) < Q0 k * Seg58.eta := by
  have heta : Seg58.eta = (etaIndex : ℚ≥0) / 2 ^ 45 := by
    norm_num [Seg58.eta, Seg58.etaIndex, etaIndex]
  have h : ((cap k : ℚ≥0) + 1) * 2 ^ 45 ≤ (Q0 k : ℚ≥0) * etaIndex := by
    exact_mod_cast Q0_spec hk
  rw [heta, ← mul_div_assoc]
  exact (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_div_iff₀ (by positivity)).2 h)

private theorem sound_of_noOverflow {k p : ℕ} (hk : 20 ≤ k ∧ k ≤ 34)
    (sh : ChainShape (2 ^ k)) (hsh : ∀ i, sh.f i ≤ fanIn k i)
    (hOverflow : ∀ i : Fin 5, fanIn k i * (tau k i.castSucc - 1) ≤ (p - 1) / 2)
    (s : Fin (2 ^ k) → ZMod p) (hs : Q0 k ≤ centeredSqNorm s) :
    eventProbability (projection p sh s) (Accept p (cap k)) ≤ (2⁻¹ : ℝ≥0∞) ^ 136 := by
  obtain ⟨h43, h40, hbudget⟩ := Seg58.certificate
  have hfan (i : Fin 5) : sh.f i * (tau k i.castSucc - 1) ≤ (p - 1) / 2 :=
    (Nat.mul_le_mul_right _ (hsh i)).trans (hOverflow i)
  have hAccept := projection_accept_le p (cap k) (Q0 k) sh (tau k) (tau_decreases k)
    hfan (fun _ => lt_final_tau hk) h43 h40 (cap_lt_Q0_mul_eta hk) s hs
  exact hAccept.trans hbudget

theorem fastbool_p64_sound {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (hsh : ∀ i, sh.f i ≤ fanIn k i) (s : Fin (2 ^ k) → ZMod p64)
    (hs : Q0 k ≤ centeredSqNorm s) :
    eventProbability (projection p64 sh s) (Accept p64 (cap k)) ≤ (2⁻¹ : ℝ≥0∞) ^ 136 := by
  exact sound_of_noOverflow hk sh hsh (noOverflow_p64 hk) s hs

theorem fastbool_p128_sound {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (hsh : ∀ i, sh.f i ≤ fanIn k i) (s : Fin (2 ^ k) → ZMod p128)
    (hs : Q0 k ≤ centeredSqNorm s) :
    eventProbability (projection p128 sh s) (Accept p128 (cap k)) ≤ (2⁻¹ : ℝ≥0∞) ^ 136 := by
  exact sound_of_noOverflow hk sh hsh (noOverflow_p128 hk) s hs

private theorem complete_of_moment {k p : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (s : Fin (2 ^ k) → ZMod p) (hs : centeredSqNorm s ≤ 2 ^ k) :
    eventProbability (projection p sh s) (fun y => ¬ Accept p (cap k) y) ≤ (2⁻¹ : ℝ≥0∞) ^ 40 := by
  refine (projection_reject_le p (cap k) (2 ^ k) 20 sh s hs).trans ?_
  rw [← mul_div_assoc]
  apply ENNReal.div_le_of_le_mul
  have hmoment : (4 : ℝ≥0) * 2 ^ 40 * (2 ^ k) ^ 20 *
      ((chiSquareMoment 43 20 : ℝ≥0) ^ 4 * chiSquareMoment 40 20) ≤
      2 ^ 100 * (cap k : ℝ≥0) ^ 20 := by
    exact_mod_cast honest_moment hk
  have hscaled : (4 : ℝ≥0) * ((2⁻¹ : ℝ≥0) ^ 100 *
      ((chiSquareMoment 43 20 : ℝ≥0) ^ 4 * chiSquareMoment 40 20) * ((2 ^ k : ℕ) : ℝ≥0) ^ 20) ≤
      (2⁻¹ : ℝ≥0) ^ 40 * (cap k : ℝ≥0) ^ 20 := by
    push_cast
    convert mul_le_mul_right hmoment ((2⁻¹ : ℝ≥0) ^ 140) using 1 <;> ring
  simpa only [chainMoment, one_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
    ENNReal.coe_ofNat, ENNReal.coe_inv_two] using ENNReal.coe_le_coe.mpr hscaled

theorem fastbool_p64_complete {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (s : Fin (2 ^ k) → ZMod p64) (hs : centeredSqNorm s ≤ 2 ^ k) :
    eventProbability (projection p64 sh s) (fun y => ¬ Accept p64 (cap k) y) ≤ (2⁻¹ : ℝ≥0∞) ^ 40
    := complete_of_moment hk sh s hs

theorem fastbool_p128_complete {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (s : Fin (2 ^ k) → ZMod p128) (hs : centeredSqNorm s ≤ 2 ^ k) :
    eventProbability (projection p128 sh s) (fun y => ¬ Accept p128 (cap k) y) ≤ (2⁻¹ : ℝ≥0∞) ^ 40
    := complete_of_moment hk sh s hs

theorem fastbool_p64_lift {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p64 ∧ 2 ^ k * Q0 k < (p64 - Q0 k) ^ 2 := by
  exact lift_p64 hk

theorem fastbool_p128_lift {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p128 ∧ 2 ^ k * Q0 k < (p128 - Q0 k) ^ 2 := by
  exact lift_p128 hk

private theorem lift_real_of_nat {k p : ℕ} (hQ : Q0 k < p)
    (h : 2 ^ k * Q0 k < (p - Q0 k) ^ 2) :
    (Q0 k : ℝ) + Real.sqrt (2 ^ k * Q0 k) < p := by
  have hQ' : (Q0 k : ℝ) < p := by exact_mod_cast hQ
  have hsq : (2 : ℝ) ^ k * Q0 k < ((p - Q0 k : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  rw [Nat.cast_sub hQ.le] at hsq
  have hsqrt := (Real.sqrt_lt' (sub_pos.mpr hQ')).2 hsq
  simpa only [add_comm] using lt_sub_iff_add_lt.mp hsqrt

/-- The same condition over the reals. -/
theorem fastbool_p64_lift_real {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    (Q0 k : ℝ) + Real.sqrt (2 ^ k * Q0 k) < p64 := by
  obtain ⟨hQ, h⟩ := fastbool_p64_lift hk
  exact lift_real_of_nat hQ h

theorem fastbool_p128_lift_real {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    (Q0 k : ℝ) + Real.sqrt (2 ^ k * Q0 k) < p128 := by
  obtain ⟨hQ, h⟩ := fastbool_p128_lift hk
  exact lift_real_of_nat hQ h

open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``fastbool_p64_sound, ``fastbool_p128_sound,
      ``fastbool_p64_complete, ``fastbool_p128_complete,
      ``fastbool_p64_lift, ``fastbool_p128_lift,
      ``fastbool_p64_lift_real, ``fastbool_p128_lift_real] do
    for ax in ← collectAxioms decl do
      unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"

end ProjectionCertificates.FastBool
