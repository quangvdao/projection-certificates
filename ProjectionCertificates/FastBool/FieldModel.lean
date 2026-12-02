/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.FastBool.Model

namespace ProjectionCertificates.FastBool

open MultiStage

variable {n p f F f' F' c : ℕ}

private noncomputable def stageField (c : ℕ) (X : Matrix (Fin f) (Fin F) (ZMod p)) :
    PMF (Matrix (Fin c) (Fin F) (ZMod p)) :=
  (EntryLaw.ternary.matrixPMF c f).map fun C =>
    let A := Matrix.of C
    A.map Int.cast * X

private noncomputable def reshapeField (e : Fin f × Fin F ≃ Fin f' × Fin F')
    (X : Matrix (Fin f) (Fin F) (ZMod p)) : PMF (Matrix (Fin f') (Fin F') (ZMod p)) :=
  PMF.pure (Matrix.of fun i j => X (e.symm (i, j)).1 (e.symm (i, j)).2)

/-- One FastBool chain in `ZMod p`. It lays out the field source using `sh.e₀` and runs five
stages of widths 43, 43, 43, 43 and 40, with the re-indexings `sh.e₁` through `sh.e₄` between
them. Each stage draws a matrix `A` with i.i.d. entries from `EntryLaw.ternary`, the same entry
law as `chain`, and left-multiplies its input by `A.map Int.cast` in `ZMod p`. -/
noncomputable def chainField (p : ℕ) (sh : ChainShape n) (s : Fin n → ZMod p) :
    PMF (Matrix (Fin 40) (Fin (sh.F 4)) (ZMod p)) :=
  let X := Matrix.of fun i j => s (sh.e₀.symm (i, j))
  stageField 43 X |>.bind (reshapeField sh.e₁) |>.bind (stageField 43)
    |>.bind (reshapeField sh.e₂) |>.bind (stageField 43)
    |>.bind (reshapeField sh.e₃) |>.bind (stageField 43)
    |>.bind (reshapeField sh.e₄) |>.bind (stageField 40)

private theorem stageField_map_valMinAbs (X : Matrix (Fin f) (Fin F) (ZMod p)) :
    (stageField c X).map (Matrix.map · ZMod.valMinAbs) =
      stageMod p EntryLaw.ternary c (X.map ZMod.valMinAbs) := by
  unfold stageField stageMod stage
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext C
  ext i j
  simp only [Function.comp_apply, MultiStage.ctr, Matrix.map_apply, centeredMod,
    Matrix.mul_apply, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]

private theorem reshapeField_map_valMinAbs (e : Fin f × Fin F ≃ Fin f' × Fin F')
    (X : Matrix (Fin f) (Fin F) (ZMod p)) :
    (reshapeField e X).map (Matrix.map · ZMod.valMinAbs) =
      TableKernel.ofFun (reshape e) (X.map ZMod.valMinAbs) := by
  rw [reshapeField, TableKernel.ofFun, PMF.pure_map]
  rfl

private theorem bind_map_valMinAbs (P : PMF (Matrix (Fin f) (Fin F) (ZMod p)))
    {K : Matrix (Fin f) (Fin F) (ZMod p) → PMF (Matrix (Fin f') (Fin F') (ZMod p))}
    {L : TableKernel f F f' F'}
    (h : ∀ X, (K X).map (Matrix.map · ZMod.valMinAbs) = L (X.map ZMod.valMinAbs)) :
    (P.bind K).map (Matrix.map · ZMod.valMinAbs) =
      (P.map (Matrix.map · ZMod.valMinAbs)).bind L := by
  rw [PMF.map_bind, PMF.bind_map]
  congr 1
  funext X
  exact h X

/-- Taking the centered representative of each output of the `ZMod p` chain gives the output law
of the centered integer chain on the centered source. -/
theorem chainField_map_valMinAbs [NeZero p] (sh : ChainShape n) (s : Fin n → ZMod p) :
    (chainField p sh s).map (Matrix.map · ZMod.valMinAbs) = chain p sh (srcTable sh s) := by
  simp only [chainField, chain, TableKernel.andThen,
    bind_map_valMinAbs _ stageField_map_valMinAbs,
    bind_map_valMinAbs _ (reshapeField_map_valMinAbs _), stageField_map_valMinAbs]
  rfl

open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``chainField_map_valMinAbs] do
    for ax in ← collectAxioms decl do
      unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"

end ProjectionCertificates.FastBool
