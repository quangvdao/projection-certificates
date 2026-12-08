import ProjectionCertificates.MultiStage.Lemmas.Moments

namespace ProjectionCertificates.FastBool

open MultiStage
open scoped ENNReal NNReal

def p64 : ℕ := 2 ^ 64 - 59
def p128 : ℕ := 2 ^ 128 - 1780711455

/-- `cap` from `params/{p64,p128}/n{k}.json` for `k = 20, …, 34` (the same for both primes). -/
def capTable : List ℕ := [111789273740375, 223578547480749, 447157094961498, 894314189922996,
  1788628379845992, 3577256759691983, 7154513519383966, 14309027038767932, 28618054077535863,
  57236108155071725, 114472216310143449, 228944432620286897, 457888865240573794,
  915777730481147587, 1831555460962295174]
/-- `radix_exponents` for `k = 20, …, 34` (the same for both primes). -/
def radixTable : List (List ℕ) := [[10,3,3,2,2], [11,3,3,2,2], [11,3,3,2,3], [12,3,3,2,3],
  [12,4,3,2,3], [13,4,3,2,3], [13,4,3,3,3], [14,4,3,3,3], [14,5,3,3,3], [15,5,3,3,3],
  [15,5,4,3,3], [15,6,4,3,3], [15,6,4,3,4], [15,6,4,4,4], [15,7,4,4,4]]
/-- `⌊√cap⌋` for `k = 20, …, 34`. -/
def sqrtCapTable : List ℕ := [10573044, 14952543, 21146089, 29905086, 42292178, 59810172,
  84584357, 119620345, 169168714, 239240690, 338337429, 478481381, 676674859, 956962763,
  1353349718]

def cap (k : ℕ) : ℕ := capTable.getD (k - 20) 0
def sqrtCap (k : ℕ) : ℕ := sqrtCapTable.getD (k - 20) 0
def radixExp (k : ℕ) (i : Fin 5) : ℕ := (radixTable.getD (k - 20) []).getD i.val 0
/-- The fan-in of stage `i` in the implementation: `2 ^ e₀` for the first core and
`43 * 2 ^ eᵢ` for the others. -/
def fanIn (k : ℕ) (i : Fin 5) : ℕ := if i = 0 then 2 ^ radixExp k i else 43 * 2 ^ radixExp k i
/-- The collapse thresholds: `τ i = 2 ^ (5 - i) * ⌊√C⌋ + 1`. -/
def tau (k : ℕ) (i : Fin 6) : ℕ := 2 ^ (5 - i.val) * sqrtCap k + 1

/-- `eta = etaIndex / 2 ^ 45`, the threshold of the `Seg58` certificate (about 3256.27). -/
def etaIndex : ℕ := 114569963854888960
/-- The source threshold `Q0 = ⌈(C + 1) / eta⌉`. -/
def Q0 (k : ℕ) : ℕ := ((cap k + 1) * 2 ^ 45 + etaIndex - 1) / etaIndex

private theorem of_paramCheck {P : ℕ → Prop} [DecidablePred P] {k : ℕ}
    (hk : 20 ≤ k ∧ k ≤ 34) (h : (List.range' 20 15).all (fun j => decide (P j)) = true) :
    P k := by
  have hmem : k ∈ List.range' 20 15 :=
    List.mem_range'_1.mpr ⟨hk.1, Nat.lt_succ_of_le hk.2⟩
  exact of_decide_eq_true (List.all_eq_true.mp h k hmem)

-- Kernel checks, each by `decide +kernel` on a Boolean over `List.range' 20 15`
-- followed by an extraction lemma. Hypothesis form: `(hk : 20 ≤ k ∧ k ≤ 34)`.
theorem sqrtCap_spec {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    sqrtCap k ^ 2 ≤ cap k ∧ cap k < (sqrtCap k + 1) ^ 2
    := of_paramCheck (P := fun j => sqrtCap j ^ 2 ≤ cap j ∧ cap j < (sqrtCap j + 1) ^ 2)
      hk (by decide +kernel)

theorem Q0_spec {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) : (cap k + 1) * 2 ^ 45 ≤ Q0 k * etaIndex
    := of_paramCheck (P := fun j => (cap j + 1) * 2 ^ 45 ≤ Q0 j * etaIndex)
      hk (by decide +kernel)

theorem noOverflow_p64 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (i : Fin 5) :
    fanIn k i * (tau k i.castSucc - 1) ≤ (p64 - 1) / 2
    := by
  exact of_paramCheck
    (P := fun j => ∀ s : Fin 5, fanIn j s * (tau j s.castSucc - 1) ≤ (p64 - 1) / 2)
    hk (by decide +kernel) i

theorem noOverflow_p128 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (i : Fin 5) :
    fanIn k i * (tau k i.castSucc - 1) ≤ (p128 - 1) / 2
    := by
  exact of_paramCheck
    (P := fun j => ∀ s : Fin 5, fanIn j s * (tau j s.castSucc - 1) ≤ (p128 - 1) / 2)
    hk (by decide +kernel) i

/-- Completeness at moment order 20: `4 · 2^40 · n^20 · ∏ᵢ chiSquareMoment cᵢ 20 ≤ 2^100 · C^20`. -/
theorem honest_moment {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    4 * 2 ^ 40 * (2 ^ k) ^ 20 * (chiSquareMoment 43 20 ^ 4 * chiSquareMoment 40 20) ≤
      2 ^ 100 * cap k ^ 20
    := of_paramCheck (P := fun j =>
      4 * 2 ^ 40 * (2 ^ j) ^ 20 * (chiSquareMoment 43 20 ^ 4 * chiSquareMoment 40 20) ≤
        2 ^ 100 * cap j ^ 20) hk (by decide +kernel)

/-- The integer-lift condition `Q0 + √(n Q0) < p`, as integers. -/
theorem lift_p64 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p64 ∧ 2 ^ k * Q0 k < (p64 - Q0 k) ^ 2
    := of_paramCheck (P := fun j => Q0 j < p64 ∧ 2 ^ j * Q0 j < (p64 - Q0 j) ^ 2)
      hk (by decide +kernel)

theorem lift_p128 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p128 ∧ 2 ^ k * Q0 k < (p128 - Q0 k) ^ 2
    := of_paramCheck (P := fun j => Q0 j < p128 ∧ 2 ^ j * Q0 j < (p128 - Q0 j) ^ 2)
      hk (by decide +kernel)

open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``sqrtCap_spec, ``Q0_spec, ``noOverflow_p64, ``noOverflow_p128, ``honest_moment,
      ``lift_p64, ``lift_p128] do
    for ax in ← collectAxioms decl do
      unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"

end ProjectionCertificates.FastBool
