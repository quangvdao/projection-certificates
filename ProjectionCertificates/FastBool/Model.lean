/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.MultiStage.Branch
import ProjectionCertificates.MultiStage.Compose.Domination

namespace ProjectionCertificates.FastBool

open MultiStage
open scoped BigOperators ENNReal NNReal

/-- The re-indexings of one FastBool chain on a source of length `n`. Stage `i` reads a table with
`f i` rows (its fan-in) and `F i` columns. Stages `0`-`3` output `43` rows and stage `4` outputs
`40` rows. -/
structure ChainShape (n : ℕ) where
  f : Fin 5 → ℕ
  F : Fin 5 → ℕ
  e₀ : Fin n ≃ Fin (f 0) × Fin (F 0)
  e₁ : Fin 43 × Fin (F 0) ≃ Fin (f 1) × Fin (F 1)
  e₂ : Fin 43 × Fin (F 1) ≃ Fin (f 2) × Fin (F 2)
  e₃ : Fin 43 × Fin (F 2) ≃ Fin (f 3) × Fin (F 3)
  e₄ : Fin 43 × Fin (F 3) ≃ Fin (f 4) × Fin (F 4)

/-- The source as an integer table: the centered representative of every coordinate of `s`, laid
out by `sh.e₀`. -/
def srcTable {n p : ℕ} (sh : ChainShape n) (s : Fin n → ZMod p) : Table (sh.f 0) (sh.F 0) :=
  Matrix.of fun k φ => (s (sh.e₀.symm (k, φ))).valMinAbs

/-- `‖ctr_p(s)‖²`: the sum of the squares of the centered representatives of `s`. -/
def centeredSqNorm {n p : ℕ} (s : Fin n → ZMod p) : ℕ :=
  ∑ i, (s i).valMinAbs.natAbs ^ 2

/-- One FastBool chain modulo `p`: five ternary stages with 43, 43, 43, 43 and 40 rows, each
centered modulo `p`, with the re-indexings of `sh` between them. -/
noncomputable def chain (p : ℕ) {n : ℕ} (sh : ChainShape n) :
    TableKernel (sh.f 0) (sh.F 0) 40 (sh.F 4) :=
  (stageMod p EntryLaw.ternary 43).andThen (TableKernel.ofFun (reshape sh.e₁)) |>.andThen
    (stageMod p EntryLaw.ternary 43) |>.andThen (TableKernel.ofFun (reshape sh.e₂)) |>.andThen
    (stageMod p EntryLaw.ternary 43) |>.andThen (TableKernel.ofFun (reshape sh.e₃)) |>.andThen
    (stageMod p EntryLaw.ternary 43) |>.andThen (TableKernel.ofFun (reshape sh.e₄)) |>.andThen
    (stageMod p EntryLaw.ternary 40)

/-- The same chain over the integers, without centering. -/
noncomputable def chainInt {n : ℕ} (sh : ChainShape n) :
    TableKernel (sh.f 0) (sh.F 0) 40 (sh.F 4) :=
  (stage EntryLaw.ternary 43).andThen (TableKernel.ofFun (reshape sh.e₁)) |>.andThen
    (stage EntryLaw.ternary 43) |>.andThen (TableKernel.ofFun (reshape sh.e₂)) |>.andThen
    (stage EntryLaw.ternary 43) |>.andThen (TableKernel.ofFun (reshape sh.e₃)) |>.andThen
    (stage EntryLaw.ternary 43) |>.andThen (TableKernel.ofFun (reshape sh.e₄)) |>.andThen
    (stage EntryLaw.ternary 40)

/-- The FastBool projection: four independent chains on the same source. -/
noncomputable def projection (p : ℕ) {n : ℕ} (sh : ChainShape n) (s : Fin n → ZMod p) :
    PMF (Fin 4 → Table 40 (sh.F 4)) :=
  piPMF fun _ : Fin 4 => chain p sh (srcTable sh s)

/-- The verifier accepts when every group's centered output has squared norm at most `C`. -/
def Accept (p C : ℕ) {F : ℕ} (y : Fin 4 → Table 40 F) : Prop :=
  ∀ g, sqNorm (MultiStage.ctr p (y g)) ≤ C

/-- The probability bound for the event that some stage of one chain collapses its input. -/
noncomputable def collapseEps : ℝ≥0∞ := 1 - (1 - (1 / 2) ^ 43) ^ 4 * (1 - (1 / 2) ^ 40)


theorem ctr_srcTable {n p : ℕ} (sh : ChainShape n) (s : Fin n → ZMod p) :
    MultiStage.ctr p (srcTable sh s) = srcTable sh s := by
  ext k φ
  simp only [MultiStage.ctr, Matrix.map_apply, srcTable, Matrix.of_apply, centeredMod,
    ZMod.coe_valMinAbs]

theorem sqNorm_srcTable {n p : ℕ} (sh : ChainShape n) (s : Fin n → ZMod p) :
    sqNorm (srcTable sh s) = centeredSqNorm s := by
  unfold sqNorm srcTable centeredSqNorm
  simp only [Matrix.of_apply]
  simpa only [Fintype.sum_prod_type] using
    sh.e₀.symm.sum_comp (fun i => (s i).valMinAbs.natAbs ^ 2)

theorem chain_modOf (p : ℕ) {n : ℕ} (sh : ChainShape n) : ModOf p (chain p sh) (chainInt sh) := by
  have hreshape {f F f' F' : ℕ} (e : Fin f × Fin F ≃ Fin f' × Fin F') :
      ModOf p (TableKernel.ofFun (reshape e)) (TableKernel.ofFun (reshape e)) :=
    ModOf.ofFun _ (fun _ => ctr_reshape.symm)
  exact ModOf.stage |>.andThen (hreshape sh.e₁) |>.andThen ModOf.stage
    |>.andThen (hreshape sh.e₂) |>.andThen ModOf.stage
    |>.andThen (hreshape sh.e₃) |>.andThen ModOf.stage
    |>.andThen (hreshape sh.e₄) |>.andThen ModOf.stage

theorem eventProbability_piPMF_forall {β : Type*} {g : ℕ} (P : PMF β) (E : β → Prop) :
    eventProbability (piPMF fun _ : Fin g => P) (fun y => ∀ i, E (y i)) =
      eventProbability P E ^ g := by
  classical
  have hindicator (y : Fin g → β) :
      (∏ i, (if E (y i) then 1 else 0 : ℝ≥0∞)) = if ∀ i, E (y i) then 1 else 0 := by
    have hprod := Fintype.prod_boole (M₀ := ℝ≥0∞) (p := fun i => E (y i))
    by_cases h : ∀ i, E (y i) <;> simpa only [h, if_true, if_false] using hprod
  simpa only [hindicator, ← eventProbability_eq_expectation, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using
    (expectation_piPMF_prod (fun _ : Fin g => P) (fun _ a => if E a then 1 else 0))

private theorem expectation_piPMF_coord {β : Type*} {g : ℕ} (P : PMF β)
    (i : Fin g) (v : β → ℝ≥0∞) :
    expectation (piPMF fun _ : Fin g => P) (fun y => v (y i)) = expectation P v := by
  let u (j : Fin g) : β → ℝ≥0∞ := if j = i then v else fun _ => 1
  have hprod (y : Fin g → β) : (∏ j, u j (y j)) = v (y i) := by
    rw [Finset.prod_eq_single i]
    · simp [u]
    · intro j _ hji
      simp [u, hji]
    · simp
  simpa only [hprod, u, apply_ite, Fintype.prod_ite_eq', expectation_const] using
    (expectation_piPMF_prod (fun _ : Fin g => P) u)

theorem eventProbability_piPMF_exists_le {β : Type*} {g : ℕ} (P : PMF β) (E : β → Prop) :
    eventProbability (piPMF fun _ : Fin g => P) (fun y => ∃ i, E (y i)) ≤
      g * eventProbability P E := by
  classical
  rw [eventProbability_eq_expectation]
  calc
    _ ≤ expectation (piPMF fun _ : Fin g => P) (fun y => ∑ i, if E (y i) then 1 else 0) := by
      apply expectation_mono
      intro y
      split_ifs with hexists
      · obtain ⟨i, hi⟩ := hexists
        simpa [hi] using
          (Finset.single_le_sum
            (f := fun j : Fin g => if E (y j) then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) (Finset.mem_univ i))
      · exact zero_le
    _ = _ := by
      rw [expectation_finset_sum]
      have hcoord (i : Fin g) :
          expectation (piPMF fun _ : Fin g => P) (fun y => if E (y i) then 1 else 0) =
            eventProbability P E := by
        rw [eventProbability_eq_expectation]
        exact expectation_piPMF_coord P i (fun a => if E a then 1 else 0)
      simp [hcoord, nsmul_eq_mul]

theorem centeredSqNorm_le_of_binary {n p : ℕ} (hp : 2 < p) (s : Fin n → ZMod p)
    (hs : ∀ i, s i = 0 ∨ s i = 1) : centeredSqNorm s ≤ n := by
  let : NeZero p := ⟨by omega⟩
  have hone : (1 : ZMod p).valMinAbs = 1 := by
    rw [ZMod.valMinAbs_def_pos, ZMod.val_one'' (by omega : p ≠ 1), if_pos (by omega)]
    rfl
  unfold centeredSqNorm
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      rcases hs i with h | h
      · simp [h]
      · simp [h, hone]
    _ = n := by simp

open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ctr_srcTable, ``sqNorm_srcTable, ``chain_modOf, ``eventProbability_piPMF_forall,
      ``eventProbability_piPMF_exists_le, ``centeredSqNorm_le_of_binary] do
    for ax in ← collectAxioms decl do
      unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"

end ProjectionCertificates.FastBool
