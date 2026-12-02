/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.MultiStage.Compose.FiniteLaw
import ProjectionCertificates.MultiStage.Compose.FiniteLawEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel checks for FastBool comparison laws

FastBool projects a source with independent groups. Each group is a chain of ternary stages, and the
verifier accepts only if every group's final energy is small. For one group with four `43`-row
stages and one `40`-row stage, the composition lemmas of `MultiStage.Compose.Domination` bound the
probability that the energy ratio of the chain is below a threshold `eta` by
`eventProbability (mulLaw D₄₀ (iidProd D₄₃ 4)) (· < eta)`, where `D₄₃` and `D₄₀` are comparison laws
whose distribution functions lie above `smallBallBound 3 (21 / 40) c`.

This file gives the Boolean checks and natural-number functions that the kernel evaluates for such a
certificate, and proves what they mean:

* `smallBallCheck E s G c d` checks, at every atom of the finite law `G` read with unit `1 / 2 ^ b`,
  that the mass below the atom is at least the small-ball bound there. The exponential is bounded
  by powers of one rational upper bound `E / 2 ^ 79` on `exp (3 * s / 2 ^ b)`, so every positive
  atom index must be a multiple of `s`. `smallBallBound_le_cdf_of_check` is the soundness lemma.
* `failNum A B n` is the numerator of the probability that a draw from `B` times the product of four
  independent draws from `A` is strictly below `n` units. The product of two draws from `A` is
  materialized once (`pairLaw`); the product of the two pairs and the draw from `B` is counted with
  the one-pass `FiniteLaw.pairMass`. `eventProbability_mulLaw_iidProd_four` is the soundness lemma.
* `budget_of_nat` turns one inequality between natural numbers into the bound `2 ^ (-136)` on the
  fourth power of the per-group failure probability.
-/

open scoped ENNReal NNReal
open ProjectionCertificates.MultiStage

namespace ProjectionCertificates.FastBool

/-- The Boolean that is `true` when every atom `(k, m)` of `G` either has `k = 0`, or has `k` a
multiple of `s` and satisfies `21 ^ c * E ^ (k / s) * 2 ^ d ≤ G.massBelow k * (40 ^ c * 2 ^ (79 *
(k / s)))`. If `exp (3 * s / 2 ^ b) ≤ E / 2 ^ 79` and `G.total = 2 ^ d`, the inequality says that
`(21 / 40) ^ c * exp (3 * k / 2 ^ b)` is at most the fraction of the mass of `G` strictly below `k`
(`smallBallBound_le_cdf_of_check`). -/
def smallBallCheck (E s : ℕ) (G : FiniteLaw) (c d : ℕ) : Bool :=
  G.atoms.all fun p => decide (p.1 = 0 ∨
    (p.1 = s * (p.1 / s) ∧
      21 ^ c * E ^ (p.1 / s) * 2 ^ d ≤ G.massBelow p.1 * (40 ^ c * (2 ^ 79) ^ (p.1 / s))))

/-- Let `exp (3 * s / 2 ^ b) ≤ E / 2 ^ 79` and `k = s * e`. If
`21 ^ c * E ^ e * 2 ^ d ≤ a * (40 ^ c * (2 ^ 79) ^ e)` between natural numbers, then
`(21 / 40) ^ c * exp (3 * (k / 2 ^ b)) ≤ a / 2 ^ d`. -/
private theorem smallBall_le_of_nat {E s b : ℕ}
    (hE : Real.exp (3 * (s : ℝ) / 2 ^ b) ≤ (E : ℝ) / 2 ^ 79)
    (c k a d : ℕ) (hk : k = s * (k / s))
    (h : 21 ^ c * E ^ (k / s) * 2 ^ d ≤ a * (40 ^ c * (2 ^ 79) ^ (k / s))) :
    (21 / 40 : ℝ) ^ c * Real.exp (3 * ((k : ℝ) / 2 ^ b)) ≤ (a : ℝ) / 2 ^ d := by
  have he : Real.exp (3 * ((k : ℝ) / 2 ^ b)) ≤ ((E : ℝ) / 2 ^ 79) ^ (k / s) := by
    calc
      Real.exp (3 * ((k : ℝ) / 2 ^ b)) = Real.exp (3 * (s : ℝ) / 2 ^ b) ^ (k / s) := by
        rw [← Real.exp_nat_mul]
        congr 1
        conv_lhs => rw [hk]
        push_cast
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hE _
  have hcast : (21 : ℝ) ^ c * (E : ℝ) ^ (k / s) * 2 ^ d ≤
      (a : ℝ) * (40 ^ c * (2 ^ 79) ^ (k / s)) := by
    exact_mod_cast h
  calc
    (21 / 40 : ℝ) ^ c * Real.exp (3 * ((k : ℝ) / 2 ^ b)) ≤
        (21 / 40 : ℝ) ^ c * ((E : ℝ) / 2 ^ 79) ^ (k / s) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((21 : ℝ) ^ c * (E : ℝ) ^ (k / s)) / (40 ^ c * (2 ^ 79) ^ (k / s)) := by
      rw [div_pow, div_pow, div_mul_div_comm]
    _ ≤ (a : ℝ) / 2 ^ d :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr hcast

/-- Soundness of `smallBallCheck`: if `exp (3 * s / 2 ^ b) ≤ E / 2 ^ 79`, `G.total = 2 ^ d` and
`smallBallCheck E s G c d = true`, then `smallBallBound 3 (21 / 40) c u` is at most the distribution
function of `G.toPMF (1 / 2 ^ b)` at `u`, for every `u`. -/
theorem smallBallBound_le_cdf_of_check {E s b : ℕ}
    (hE : Real.exp (3 * (s : ℝ) / 2 ^ b) ≤ (E : ℝ) / 2 ^ 79)
    (G : FiniteLaw) (c d : ℕ) (htotal : G.total = 2 ^ d)
    (hc : smallBallCheck E s G c d = true) :
    ∀ u, smallBallBound 3 (21 / 40) c u ≤ cdf (G.toPMF (1 / 2 ^ b)) u := by
  apply FiniteLaw.smallBallBound_le_cdf_toPMF
  · rw [htotal]
    positivity
  · norm_num
  · norm_num
  · intro k m hmem hk
    simp only [smallBallCheck] at hc
    have h := List.all_eq_true.mp hc (k, m) hmem
    simp only [decide_eq_true_eq] at h
    rcases h with hzero | ⟨hgrid, hbound⟩
    · exact (by omega : False).elim
    · rw [htotal]
      have hb := smallBall_le_of_nat hE c k (G.massBelow k) d hgrid hbound
      have hu : ((((k : ℚ≥0) * (1 / 2 ^ b) : ℚ≥0)) : ℝ) = (k : ℝ) / 2 ^ b := by
        push_cast
        ring
      rw [hu]
      push_cast
      exact hb

/-- The finite law with atoms `FiniteLaw.mergedPairs (· * ·) A.atoms`: one atom for each unordered
pair of atoms of `A`, merged by index. Read with unit `u * u`, it is the law of the product of two
independent draws from `A.toPMF u` (`FiniteLaw.toPMF_mergedPairs_mul`). -/
def pairLaw (A : FiniteLaw) : FiniteLaw := ⟨FiniteLaw.mergedPairs (· * ·) A.atoms⟩

/-- The sum, over the atoms `(z, m)` of `B`, of `m` times `FiniteLaw.pairMass` of `pairLaw A` with
itself for the relation `z * (v * w) < n`. By `eventProbability_mulLaw_iidProd_four`, divided by
`B.total * A.total ^ 4`, it is the probability that a draw from `B` times the product of four
independent draws from `A` is strictly below `n` units. -/
def failNum (A B : FiniteLaw) (n : ℕ) : ℕ :=
  FiniteLaw.weightedSum B.atoms fun z =>
    FiniteLaw.pairMass (fun v w => z * (v * w) < n) (pairLaw A).atoms (pairLaw A).atoms

/-- Let `A.total ≠ 0`, `B.total ≠ 0` and `0 < u`, and let the indices of the atoms of `pairLaw A` be
nondecreasing. Then the probability that a draw from `B.toPMF u` times the product of four
independent draws from `A.toPMF u` is strictly below `n * u ^ 5` is `failNum A B n` divided by
`B.total * A.total ^ 4`. -/
theorem eventProbability_mulLaw_iidProd_four (A B : FiniteLaw) (u : ℚ≥0) (n : ℕ)
    (hA : A.total ≠ 0) (hB : B.total ≠ 0) (hu : 0 < u)
    (hs : (pairLaw A).atoms.Pairwise (fun a b => a.1 ≤ b.1)) :
    eventProbability (mulLaw (B.toPMF u) (iidProd (A.toPMF u) 4))
        (· < (n : ℚ≥0) * (u * ((u * u) * (u * u)))) =
      (failNum A B n : ℝ≥0∞) / (B.total * A.total ^ 4 : ℕ) := by
  have hPt : (pairLaw A).total = A.total ^ 2 :=
    FiniteLaw.total_mergedPairs (· * ·) A Nat.mul_comm
  have hP : (pairLaw A).total ≠ 0 := by rw [hPt]; positivity
  have hpair : (pairLaw A).toPMF (u * u) = mulLaw (A.toPMF u) (A.toPMF u) :=
    FiniteLaw.toPMF_mergedPairs_mul A u hA
  have hPP : ((pairLaw A).mul (pairLaw A)).total ≠ 0 := by
    rw [FiniteLaw.total_mul]
    exact mul_ne_zero hP hP
  have hfour : iidProd (A.toPMF u) 4 =
      ((pairLaw A).mul (pairLaw A)).toPMF ((u * u) * (u * u)) := by
    rw [FiniteLaw.toPMF_mul _ _ _ _ hP hP, hpair, iidProd_four]
  have htot : (B.mul ((pairLaw A).mul (pairLaw A))).total = B.total * A.total ^ 4 := by
    rw [FiniteLaw.total_mul, FiniteLaw.total_mul, hPt]
    ring
  rw [hfour, ← FiniteLaw.toPMF_mul B _ u _ hB hPP,
    FiniteLaw.eventProbability_toPMF _ _ _ (by rw [htot]; positivity), htot]
  have hind : ∀ k : ℕ, (k : ℚ≥0) * (u * ((u * u) * (u * u))) <
      (n : ℚ≥0) * (u * ((u * u) * (u * u))) ↔ k < n := by
    intro k
    rw [mul_lt_mul_iff_left₀ (by positivity)]
    exact_mod_cast Iff.rfl
  simp only [hind]
  congr 2
  rw [FiniteLaw.eventMass_eq_weightedSum]
  unfold FiniteLaw.mul
  rw [FiniteLaw.weightedSum_combine]
  unfold failNum
  congr 1
  funext z
  rw [FiniteLaw.weightedSum_combine]
  symm
  apply FiniteLaw.pairMass_eq_weightedSum _ _ _ _ hs hs
  intro a b c d hac hbd h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left z (Nat.mul_le_mul hac hbd)) h

/-- If `0 < D` and `(N + e) ^ 4 * 2 ^ 136 ≤ D ^ 4` between natural numbers, then
`(N / D + e / D) ^ 4 ≤ 2⁻¹ ^ 136` in `ℝ≥0∞`. -/
theorem budget_of_nat (N e D : ℕ) (hD : 0 < D) (h : (N + e) ^ 4 * 2 ^ 136 ≤ D ^ 4) :
    ((N : ℝ≥0∞) / D + (e : ℝ≥0∞) / D) ^ 4 ≤ (2⁻¹ : ℝ≥0∞) ^ 136 := by
  have hD' : (D : ℝ≥0) ≠ 0 := by exact_mod_cast hD.ne'
  have key : ((N : ℝ≥0) / D + (e : ℝ≥0) / D) ^ 4 ≤ (2⁻¹ : ℝ≥0) ^ 136 := by
    have h' : ((N : ℝ≥0) + e) ^ 4 * 2 ^ 136 ≤ (D : ℝ≥0) ^ 4 := by exact_mod_cast h
    rw [← add_div, div_pow, div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact h'
  have hc := ENNReal.coe_le_coe.mpr key
  simpa only [ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_div hD', ENNReal.coe_natCast,
    ENNReal.coe_inv_two] using hc

end ProjectionCertificates.FastBool
