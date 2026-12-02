/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.FastBool.Model
import ProjectionCertificates.FastBool.Params
import ProjectionCertificates.MultiStage.Lemmas.Collapse
import ProjectionCertificates.MultiStage.Lemmas.NoOverflow
import ProjectionCertificates.Certificates.Families.MultiStage.CosineSup

/-!
# FastBool soundness

Run each chain over the integers from its centered source and record whether a stage maps a
large table to a small one. The centered output has the modular chain's law. If that output
passes the norm check and the flag is false, the final table is already centered and its
squared norm ratio is below `η`.
-/

namespace ProjectionCertificates.FastBool

open MultiStage
open scoped ENNReal NNReal

/-- Every table `Y` in the support of `stage μ c X` is `A * X` for a matrix `A` whose entries have
absolute value at most `μ.bound`. -/
private theorem stage_support_witness {f F c : ℕ} (μ : EntryLaw) (X : Table f F)
    {Y : Table c F} (hY : Y ∈ (stage μ c X).support) :
    ∃ A : Matrix (Fin c) (Fin f) ℤ, (∀ i j, (A i j).natAbs ≤ μ.bound) ∧ Y = A * X := by
  rcases (PMF.mem_support_map_iff _ _ _).1 hY with ⟨A, hA, rfl⟩
  rw [EntryLaw.matrixPMF, uniformPiMap] at hA
  rcases (PMF.mem_support_map_iff _ _ _).1 hA with ⟨s, _, rfl⟩
  exact ⟨_, fun i j => μ.natAbs_value_le (s i j), rfl⟩

/-- A stage maps the zero table to the zero table: every `Y` in the support of `stage μ c 0` is
zero. -/
private theorem stage_support_zero {f F c : ℕ} (μ : EntryLaw)
    {Y : Table c F} (hY : Y ∈ (stage μ c (0 : Table f F)).support) : Y = 0 := by
  obtain ⟨A, _, rfl⟩ := stage_support_witness μ _ hY
  exact Matrix.mul_zero A

/-- Centering modulo `p` does not change whether a table is small at `τ`. -/
private theorem isSmall_ctr {f F : ℕ} (p τ : ℕ) (X : Table f F) :
    IsSmall p τ (MultiStage.ctr p X) ↔ IsSmall p τ X := by
  change (∀ i j, (MultiStage.ctr p (MultiStage.ctr p X) i j).natAbs < τ) ↔
    ∀ i j, (MultiStage.ctr p X i j).natAbs < τ
  rw [ctr_ctr]

/-- If `2 * (τ' - 1) < τ` and `X` is large at `τ`, an integer ternary stage with `c` rows maps `X`
to a table that is small at `τ'` with probability at most `(1 / 2) ^ c`. -/
private theorem stage_integer_collapse_le {f F c : ℕ} {p τ τ' : ℕ}
    (hτ : 2 * (τ' - 1) < τ) (X : Table f F) (hX : IsLarge p τ X) :
    eventProbability (stage EntryLaw.ternary c X) (IsSmall p τ') ≤
      (1 / 2 : ℝ≥0∞) ^ c := by
  have h := stage_collapse_le EntryLaw.ternary EntryLaw.ternary_noTwoConsecutiveBound
    hτ c X hX
  rw [stageMod, eventProbability_map] at h
  exact (eventProbability_congr _ (fun Y => (isSmall_ctr p τ' Y).symm)).trans_le h

/-- Apply one integer ternary stage with `c` rows to the table of a pair drawn from `Q`. The Boolean
of the result is `true` if it was `true` before or if the stage maps a table that is large at `τ` to
one that is small at `τ'`. -/
private noncomputable def extendBranch {f F : ℕ} (Q : PMF (Table f F × Bool))
    (p τ τ' c : ℕ) : PMF (Table c F × Bool) := by
  classical
  exact Q.bind fun z => (stage EntryLaw.ternary c z.1).map fun Y =>
    (Y, z.2 || decide (IsLarge p τ z.1 ∧ IsSmall p τ' Y))

/-- The flag records whether any stage has collapsed its input. At threshold `τ`, `σ` bounds
the probability of a false flag from below and `D` is the comparison law for the squared norm
divided by the initial squared norm `s`. A small table with a false flag is already centered. -/
private structure ChainInvariant {f F : ℕ} (Q : PMF (Table f F × Bool))
    (p τ : ℕ) (s : ℚ≥0) (σ : ℝ≥0∞) (D : PMF ℚ≥0) : Prop where
  survival : σ ≤ eventProbability Q (fun z => z.2 = false)
  domination : StochGe Q (fun z => (sqNorm z.1 : ℚ≥0) / s) D
  ctr_eq_self : ∀ z ∈ Q.support, z.2 = false → IsSmall p τ z.1 → MultiStage.ctr p z.1 = z.1

/-- The `ctr_eq_self` property of `ChainInvariant` carries over from `Q` at `τ` to
`extendBranch Q p τ τ' c` at `τ'` when `f * (τ - 1) ≤ (p - 1) / 2`. -/
private theorem extendBranch_ctr_eq_self {f F c : ℕ} {Q : PMF (Table f F × Bool)}
    {p τ τ' : ℕ} {s : ℚ≥0} {σ : ℝ≥0∞} {D : PMF ℚ≥0}
    (hQ : ChainInvariant Q p τ s σ D) (hfan : f * (τ - 1) ≤ (p - 1) / 2) :
    ∀ z ∈ (extendBranch Q p τ τ' c).support,
      z.2 = false → IsSmall p τ' z.1 → MultiStage.ctr p z.1 = z.1 := by
  classical
  intro z hz hgood hsmall
  rcases (PMF.mem_support_bind_iff _ _ _).1 hz with ⟨x, hx, hz⟩
  rcases (PMF.mem_support_map_iff _ _ _).1 hz with ⟨Y, hY, rfl⟩
  have hxgood : x.2 = false := by simpa using (Bool.or_eq_false_iff.1 hgood).1
  have hxsmall : IsSmall p τ x.1 := by
    apply not_isLarge_iff_isSmall.mp
    intro hlarge
    simpa [hlarge, hsmall] using (Bool.or_eq_false_iff.1 hgood).2
  obtain ⟨A, hA, rfl⟩ := stage_support_witness EntryLaw.ternary _ hY
  rw [ctr_mul_eq_mul_ctr A x.1 hA hxsmall (by simpa [EntryLaw.ternary] using hfan)]
  rw [hQ.ctr_eq_self x hx hxgood hxsmall]

/-- The `survival` property of `ChainInvariant` carries over from `Q` to `extendBranch Q p τ τ' c`
when `2 * (τ' - 1) < τ`: the Boolean stays `false` with probability at least
`σ * (1 - (1 / 2) ^ c)`. -/
private theorem extendBranch_survival {f F c : ℕ} {Q : PMF (Table f F × Bool)}
    {p τ τ' : ℕ} {s : ℚ≥0} {σ : ℝ≥0∞} {D : PMF ℚ≥0}
    (hQ : ChainInvariant Q p τ s σ D) (hτ : 2 * (τ' - 1) < τ) :
    σ * (1 - (1 / 2 : ℝ≥0∞) ^ c) ≤
      eventProbability (extendBranch Q p τ τ' c) (fun z => z.2 = false) := by
  classical
  let δ : ℝ≥0∞ := (1 / 2) ^ c
  have hcond (x : Table f F × Bool) :
      (if x.2 = false then 1 - δ else 0) ≤
        eventProbability ((stage EntryLaw.ternary c x.1).map fun Y =>
          (Y, x.2 || decide (IsLarge p τ x.1 ∧ IsSmall p τ' Y)))
          (fun z => z.2 = false) := by
    rw [eventProbability_map]
    by_cases hx : x.2 = false
    · simp only [hx, ↓reduceIte, Bool.false_or, decide_eq_false_iff_not]
      rw [eventProbability_not]
      apply tsub_le_tsub_left
      by_cases hlarge : IsLarge p τ x.1
      · simpa [hlarge, δ] using stage_integer_collapse_le hτ x.1 hlarge (c := c)
      · simp [eventProbability_eq_tsum, hlarge]
    · simp [hx]
  rw [extendBranch, eventProbability_bind]
  unfold expectation
  calc
    σ * (1 - δ) ≤ eventProbability Q (fun z => z.2 = false) * (1 - δ) :=
      mul_le_mul' hQ.survival le_rfl
    _ = ∑' x, Q x * (if x.2 = false then 1 - δ else 0) := by
      rw [eventProbability_eq_tsum, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro x
      by_cases hx : x.2 = false <;> simp [hx]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (hcond x)

/-- Extending the chain multiplies its comparison law by an independent draw from `Dc` when the
distribution function of `Dc` is at least `smallBallBound 3 (21 / 40) c`. -/
private theorem extendBranch_domination {f F c : ℕ} {Q : PMF (Table f F × Bool)}
    {p τ τ' : ℕ} {s : ℚ≥0} {σ : ℝ≥0∞} {D Dc : PMF ℚ≥0}
    (hQ : ChainInvariant Q p τ s σ D)
    (hDc : ∀ u, smallBallBound 3 (21 / 40) c u ≤ cdf Dc u) :
    StochGe (extendBranch Q p τ τ' c) (fun z => (sqNorm z.1 : ℚ≥0) / s)
      (mulLaw D Dc) := by
  classical
  have hprod := StochGe.bind_mul Q (fun x => stage EntryLaw.ternary c x.1)
    (fun x => (sqNorm x.1 : ℚ≥0) / s)
    (fun x Y => (sqNorm Y : ℚ≥0) / sqNorm x.1) hQ.domination
    (fun x hx => stage_stochGe EntryLaw.ternary EntryLaw.ternary_mgfConstant
      (by norm_num) c x.1 (by
        intro hz
        apply hx
        simp [hz, sqNorm]) hDc)
  have hm := StochGe.map hprod
    (fun z => (z.2, z.1.2 || decide (IsLarge p τ z.1.1 ∧ IsSmall p τ' z.2)))
    (fun z => (sqNorm z.1 : ℚ≥0) / s) (by
      rintro ⟨x, Y⟩ hxy
      rcases (PMF.mem_support_bind_iff _ _ _).1 hxy with ⟨x', _, hxy⟩
      rcases (PMF.mem_support_map_iff _ _ _).1 hxy with ⟨Y', hY', heq⟩
      cases heq
      dsimp
      by_cases hz : sqNorm x.1 = 0
      · have hx0 := sqNorm_eq_zero_iff.mp hz
        have hy0 := stage_support_zero EntryLaw.ternary (hx0 ▸ hY')
        simp [hy0, sqNorm]
      · have hn : (sqNorm x.1 : ℚ≥0) ≠ 0 := by exact_mod_cast hz
        field_simp)
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, extendBranch] using hm

/-- The centered source starts with a false flag and norm ratio one. -/
private theorem chainInvariant_initial {f F : ℕ} (p τ : ℕ) (X : Table f F)
    (hX : MultiStage.ctr p X = X) (hpos : (sqNorm X : ℚ≥0) ≠ 0) :
    ChainInvariant (PMF.pure (X, false)) p τ (sqNorm X) 1 (PMF.pure 1) := by
  constructor
  · simp [eventProbability, PMF.pure_map]
  · intro u
    simp [cdf, eventProbability, PMF.pure_map, div_self hpos]
  · intro z hz _ _
    have hz' : z = (X, false) := by simpa using hz
    simpa [hz'] using hX

/-- One stage propagates the invariant using the collapse, fan-in and small-ball bounds. -/
private theorem chainInvariant_extend {f F c : ℕ} {Q : PMF (Table f F × Bool)}
    {p τ τ' : ℕ} {s : ℚ≥0} {σ : ℝ≥0∞} {D Dc : PMF ℚ≥0}
    (hQ : ChainInvariant Q p τ s σ D) (hτ : 2 * (τ' - 1) < τ)
    (hfan : f * (τ - 1) ≤ (p - 1) / 2)
    (hDc : ∀ u, smallBallBound 3 (21 / 40) c u ≤ cdf Dc u) :
    ChainInvariant (extendBranch Q p τ τ' c) p τ' s
      (σ * (1 - (1 / 2 : ℝ≥0∞) ^ c)) (mulLaw D Dc) :=
  ⟨extendBranch_survival hQ hτ, extendBranch_domination hQ hDc,
    extendBranch_ctr_eq_self hQ hfan⟩

/-- Re-indexing does not change whether a table is small at `τ`. -/
private theorem isSmall_reshape {f F f' F' : ℕ} (p τ : ℕ)
    (e : Fin f × Fin F ≃ Fin f' × Fin F') (X : Table f F) :
    IsSmall p τ (reshape e X) ↔ IsSmall p τ X := by
  rw [← not_isLarge_iff_isSmall, isLarge_reshape, not_isLarge_iff_isSmall]

/-- Re-index the table of a pair drawn from `Q` by `e` and keep the Boolean. -/
private noncomputable def reshapeBranch {f F f' F' : ℕ}
    (e : Fin f × Fin F ≃ Fin f' × Fin F') (Q : PMF (Table f F × Bool)) :
    PMF (Table f' F' × Bool) := Q.map fun z => (reshape e z.1, z.2)

/-- If `Q` satisfies `ChainInvariant`, so does `reshapeBranch e Q`, with the same parameters. -/
private theorem chainInvariant_reshape {f F f' F' : ℕ} {Q : PMF (Table f F × Bool)}
    {p τ : ℕ} {s : ℚ≥0} {σ : ℝ≥0∞} {D : PMF ℚ≥0}
    (hQ : ChainInvariant Q p τ s σ D)
    (e : Fin f × Fin F ≃ Fin f' × Fin F') :
    ChainInvariant (reshapeBranch e Q) p τ s σ D := by
  constructor
  · simpa only [reshapeBranch, eventProbability_map] using hQ.survival
  · exact StochGe.map hQ.domination _ _ (fun z _ => by simp [sqNorm_reshape])
  · intro z hz hg hs
    rcases (PMF.mem_support_map_iff _ _ _).1 hz with ⟨x, hx, rfl⟩
    rw [ctr_reshape, hQ.ctr_eq_self x hx hg ((isSmall_reshape p τ e x.1).mp hs)]

/-- The law of the table of `extendBranch Q p τ τ' c` is the law of the table of `Q` followed by an
integer ternary stage with `c` rows. -/
private theorem extendBranch_marginal {f F : ℕ} (Q : PMF (Table f F × Bool))
    (p τ τ' c : ℕ) :
    (extendBranch Q p τ τ' c).map Prod.fst =
      (Q.map Prod.fst).bind (stage EntryLaw.ternary c) := by
  simp only [extendBranch, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  congr 1
  funext x
  exact PMF.map_id _

/-- The law of the table of `reshapeBranch e Q` is the law of the table of `Q` re-indexed by `e`. -/
private theorem reshapeBranch_marginal {f F f' F' : ℕ}
    (e : Fin f × Fin F ≃ Fin f' × Fin F') (Q : PMF (Table f F × Bool)) :
    (reshapeBranch e Q).map Prod.fst = (Q.map Prod.fst).map (reshape e) := by
  simp only [reshapeBranch, PMF.map_comp, Function.comp_def]

/-- The flagged integer chain has the modular chain as its centered table marginal. -/
private theorem chain_law {n : ℕ} (p : ℕ) (sh : ChainShape n) (τ : Fin 6 → ℕ)
    (hτ : ∀ i : Fin 5, 2 * (τ i.succ - 1) < τ i.castSucc)
    (hfan : ∀ i : Fin 5, sh.f i * (τ i.castSucc - 1) ≤ (p - 1) / 2)
    {D43 D40 : PMF ℚ≥0}
    (h43 : ∀ u, smallBallBound 3 (21 / 40) 43 u ≤ cdf D43 u)
    (h40 : ∀ u, smallBallBound 3 (21 / 40) 40 u ≤ cdf D40 u)
    (S : Table (sh.f 0) (sh.F 0)) (hs : (sqNorm (MultiStage.ctr p S) : ℚ≥0) ≠ 0) :
    ∃ Q : PMF (Table 40 (sh.F 4) × Bool),
      Q.map (fun z => MultiStage.ctr p z.1) = chain p sh S ∧
      ChainInvariant Q p (τ 5) (sqNorm (MultiStage.ctr p S))
        ((1 - (1 / 2) ^ 43) ^ 4 * (1 - (1 / 2) ^ 40)) (mulLaw D40 (iidProd D43 4)) := by
  let X := MultiStage.ctr p S
  let Q₀ := PMF.pure (X, false)
  let Q₁ := reshapeBranch sh.e₁ (extendBranch Q₀ p (τ 0) (τ 1) 43)
  let Q₂ := reshapeBranch sh.e₂ (extendBranch Q₁ p (τ 1) (τ 2) 43)
  let Q₃ := reshapeBranch sh.e₃ (extendBranch Q₂ p (τ 2) (τ 3) 43)
  let Q₄ := reshapeBranch sh.e₄ (extendBranch Q₃ p (τ 3) (τ 4) 43)
  let Q₅ := extendBranch Q₄ p (τ 4) (τ 5) 40
  have next43 {f F L τin τout : ℕ} {Q : PMF (Table f F × Bool)}
      (hQ : ChainInvariant Q p τin (sqNorm X) ((1 - (1 / 2) ^ 43) ^ L) (iidProd D43 L))
      (hthreshold : 2 * (τout - 1) < τin) (hfanin : f * (τin - 1) ≤ (p - 1) / 2) :
      ChainInvariant (extendBranch Q p τin τout 43) p τout (sqNorm X)
        ((1 - (1 / 2) ^ 43) ^ (L + 1)) (iidProd D43 (L + 1)) := by
    rw [pow_succ, iidProd, mulLaw_comm D43]
    exact chainInvariant_extend hQ hthreshold hfanin h43
  have h₀ : ChainInvariant Q₀ p (τ 0) (sqNorm X) ((1 - (1 / 2) ^ 43) ^ 0) (iidProd D43 0) := by
    simpa only [pow_zero, iidProd] using chainInvariant_initial p (τ 0) X ctr_ctr hs
  have h₁ := chainInvariant_reshape (next43 h₀ (hτ 0) (hfan 0)) sh.e₁
  have h₂ := chainInvariant_reshape (next43 h₁ (hτ 1) (hfan 1)) sh.e₂
  have h₃ := chainInvariant_reshape (next43 h₂ (hτ 2) (hfan 2)) sh.e₃
  have h₄ := chainInvariant_reshape (next43 h₃ (hτ 3) (hfan 3)) sh.e₄
  have h₅ := chainInvariant_extend h₄ (hτ 4) (hfan 4) h40
  refine ⟨Q₅, ?_, ?_⟩
  · have hmarg : Q₅.map Prod.fst = chainInt sh X := by
      dsimp only [Q₅, Q₄, Q₃, Q₂, Q₁, Q₀]
      simp only [extendBranch_marginal, reshapeBranch_marginal, PMF.pure_map, PMF.pure_bind]
      simp only [chainInt, TableKernel.andThen, TableKernel.ofFun, PMF.bind_bind,
        PMF.map, Function.comp_def]
    have hcenter : chain p sh X = chain p sh S := by
      have hstage : stageMod p EntryLaw.ternary 43 X =
          stageMod p EntryLaw.ternary 43 S := stageMod_congr ctr_ctr
      simp only [chain, TableKernel.andThen]
      rw [hstage]
    calc
      Q₅.map (fun z => MultiStage.ctr p z.1) =
          (Q₅.map Prod.fst).map (MultiStage.ctr p) := by rw [PMF.map_comp]; rfl
      _ = (chainInt sh X).map (MultiStage.ctr p) := by rw [hmarg]
      _ = chain p sh X := by simpa only [X, ctr_ctr] using (chain_modOf p sh X).symm
      _ = chain p sh S := hcenter
  · rw [mulLaw_comm D40]
    exact h₅

/-- Each squared entry of a centered table is bounded by its squared norm. -/
private theorem accepted_isSmall {f F p C τ : ℕ}
    (hcap : ∀ z : ℕ, z ^ 2 ≤ C → z < τ) {Y : Table f F}
    (hY : sqNorm (MultiStage.ctr p Y) ≤ C) : IsSmall p τ Y := by
  intro i j
  apply hcap
  exact (Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    ((Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ i)).trans hY)

/-- The strict source threshold implies a strict bound on the accepted norm ratio. -/
private theorem acceptance_ratio_lt {C threshold x y : ℕ} {η : ℚ≥0}
    (hη : (C : ℚ≥0) < threshold * η) (hx : threshold ≤ x) (hy : y ≤ C) :
    (y : ℚ≥0) / x < η := by
  have hx' : (threshold : ℚ≥0) ≤ x := by exact_mod_cast hx
  have hy' : (y : ℚ≥0) ≤ C := by exact_mod_cast hy
  have hthreshold : (C : ℚ≥0) < (x : ℚ≥0) * η :=
    hη.trans_le (mul_le_mul_left hx' η)
  have hxpos : (0 : ℚ≥0) < x := by
    by_contra! h
    have hzero : (x : ℚ≥0) = 0 := le_antisymm h zero_le
    simp [hzero] at hthreshold
  exact (div_lt_iff₀' hxpos).mpr (hy'.trans_lt hthreshold)

theorem chain_accept_le {n : ℕ} (p C Q0 : ℕ) (sh : ChainShape n) (τ : Fin 6 → ℕ)
    (hτ : ∀ i : Fin 5, 2 * (τ i.succ - 1) < τ i.castSucc)
    (hfan : ∀ i : Fin 5, sh.f i * (τ i.castSucc - 1) ≤ (p - 1) / 2)
    (hcap : ∀ z : ℕ, z ^ 2 ≤ C → z < τ 5)
    {D43 D40 : PMF ℚ≥0}
    (h43 : ∀ u, smallBallBound 3 (21 / 40) 43 u ≤ cdf D43 u)
    (h40 : ∀ u, smallBallBound 3 (21 / 40) 40 u ≤ cdf D40 u)
    {η : ℚ≥0} (hη : (C : ℚ≥0) < Q0 * η)
    (S : Table (sh.f 0) (sh.F 0)) (hS : Q0 ≤ sqNorm (MultiStage.ctr p S)) :
    eventProbability (chain p sh S) (fun y => sqNorm (MultiStage.ctr p y) ≤ C) ≤
      eventProbability (mulLaw D40 (iidProd D43 4)) (· < η) + collapseEps := by
  have hthreshold : 0 < Q0 := by
    by_contra! h
    have hzero : Q0 = 0 := Nat.eq_zero_of_le_zero h
    simp [hzero] at hη
  have hspos : (sqNorm (MultiStage.ctr p S) : ℚ≥0) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hthreshold.trans_le hS))
  obtain ⟨Q, hQmod, hQ⟩ := chain_law p sh τ hτ hfan h43 h40 S hspos
  let V : Table 40 (sh.F 4) × Bool → ℚ≥0 := fun z =>
    (sqNorm z.1 : ℚ≥0) / sqNorm (MultiStage.ctr p S)
  have hcollapse : eventProbability Q (fun z => z.2 = true) ≤ collapseEps := by
    have hnot : eventProbability Q (fun z => z.2 = true) =
        eventProbability Q (fun z => ¬ z.2 = false) :=
      eventProbability_congr Q (fun z => by cases z.2 <;> simp)
    rw [hnot, eventProbability_not, collapseEps]
    exact tsub_le_tsub_left hQ.survival 1
  have hcase : ∀ z ∈ Q.support, sqNorm (MultiStage.ctr p z.1) ≤ C →
      V z < η ∨ z.2 = true := by
    intro z hz hacc
    cases hflag : z.2
    · apply Or.inl
      have hctr := hQ.ctr_eq_self z hz hflag (accepted_isSmall hcap hacc)
      exact acceptance_ratio_lt hη hS (hctr ▸ hacc)
    · exact Or.inr rfl
  rw [← hQmod, eventProbability_map]
  simp only [ctr_ctr]
  exact (eventProbability_mono_of_support Q hcase).trans
    ((eventProbability_le_add Q _ _ _ (fun _ h => h)).trans
      (add_le_add (StochGe.eventProbability_lt_le hQ.domination η) hcollapse))

theorem projection_accept_le {n : ℕ} (p C Q0 : ℕ) (sh : ChainShape n) (τ : Fin 6 → ℕ)
    (hτ : ∀ i : Fin 5, 2 * (τ i.succ - 1) < τ i.castSucc)
    (hfan : ∀ i : Fin 5, sh.f i * (τ i.castSucc - 1) ≤ (p - 1) / 2)
    (hcap : ∀ z : ℕ, z ^ 2 ≤ C → z < τ 5)
    {D43 D40 : PMF ℚ≥0}
    (h43 : ∀ u, smallBallBound 3 (21 / 40) 43 u ≤ cdf D43 u)
    (h40 : ∀ u, smallBallBound 3 (21 / 40) 40 u ≤ cdf D40 u)
    {η : ℚ≥0} (hη : (C : ℚ≥0) < Q0 * η)
    (s : Fin n → ZMod p) (hs : Q0 ≤ centeredSqNorm s) :
    eventProbability (projection p sh s) (Accept p C) ≤
      (eventProbability (mulLaw D40 (iidProd D43 4)) (· < η) + collapseEps) ^ 4 := by
  unfold projection Accept
  rw [eventProbability_piPMF_forall (g := 4) (chain p sh (srcTable sh s))
    (fun y => sqNorm (MultiStage.ctr p y) ≤ C)]
  apply pow_le_pow_left'
  apply chain_accept_le p C Q0 sh τ hτ hfan hcap h43 h40 hη
  rwa [ctr_srcTable, sqNorm_srcTable]

open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``chain_accept_le, ``projection_accept_le] do
    for ax in ← collectAxioms decl do
      unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"

end ProjectionCertificates.FastBool
