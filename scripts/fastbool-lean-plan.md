# Plan: end-to-end Lean proofs of FastBool's projection guarantees

Goal: the paper can say "The projection's soundness error (at most 2^-136) and
honest rejection probability (at most 2^-40) are formally verified in Lean,
for every size and prime we use." Both bounds are proved as `≤`, not `<`
(see Risks 3).

This plan replaces the implementation work with six dispatch briefs (B0-B5)
and one optional brief (B6). Nothing in the Lean sources has changed yet. The
only other change in the commit that adds this plan is
`scripts/macpro_check.sh`, the build helper that every brief's checks use.

## 1. Findings

### 1.1 Soundness holds for an unbounded source

The Aerie norm-check proof (`Aerie/NormCheck.lean`,
`normCheck_accept_le_comparison`) already takes an arbitrary integer table `S`
with only the hypothesis `P.soundSqNorm ≤ sqNorm (ctr P.p S)`. Aerie's
bounded-coefficient hypotheses enter only in `Aerie/Lift.lean` and the ring
check, which FastBool does not use. The steps that look like they need a
bound do not:

* The chain runs over the integers from `X = ctr p S`, so the starting table
  is its own centering whatever its size (`branchInvariant_initial` needs only
  `ctr p X = X`).
* The no-overflow hypothesis `f_i * (τ_i - 1) ≤ (p - 1) / 2` is used only for
  tables that are small at `τ_i` and whose collapse flag is still false
  (`extendBranch_ctr_eq_self`). A large source is either collapsed (flag set,
  probability at most `2^-43` per stage) or stays large, and then the final
  acceptance (all centered outputs below `√C`) forces a collapse somewhere.
* `stage_collapse_le` works modulo `p` for every table that is large at `τ`,
  with no bound on its entries.
* `stage_stochGe` and `StochGe.bind_mul` work over the integers for every
  nonzero table.

So the FastBool soundness theorem needs only `‖ctr_p(s)‖² ≥ Q0`, the fan-in
bounds and the thresholds below. I checked the numbers for all 30 (prime, n)
pairs (Section 6): with `τ_5 = ⌊√C⌋ + 1` and `τ_i - 1 = 2^(5-i) ⌊√C⌋`, every
no-overflow inequality holds with at least 10.7 bits to spare for p64 and
74.7 bits for p128.

### 1.2 The completeness moment bound already exists

`MultiStage/Lemmas/Moments.lean` proves `stage_moment_le`, and
`MultiStage/Compose/Moments.lean` wraps it as `MomentBound.stage`:

```
MomentBound (stage μ c) t ((s2 : ℝ≥0∞) ^ t * chiSquareMoment c t)
```

with `chiSquareMoment c t = ∏ j < t, (c + 2 j)`. With
`EntryLaw.ternary_momentDominated : ternary.MomentDominated (1 / 2)` this is
`(1/2)^t ∏ (c + 2j) = (c/2)_t`, exactly the bound used in
`fastbool-params/src/cap.rs`. `MomentBound.andThen`, `MomentBound.ofFun` (for
re-indexings) and `MomentBound.tail_le` (Markov) also exist, and
`Aerie/Main.lean` (`normCheck_reject_le`) shows the full pattern: write the
modular kernel as the integer kernel followed by centering (`ModOf`), use
`sqNorm_ctr_le`, then Markov. FastBool's completeness is the same proof
without branches.

The parameters pass at moment order `t = 20` for every n, but with almost no
slack: the per-size bound is 2^-40.0000 to four decimals (the cap is the
smallest integer that passes). The kernel check is exact, so this is not a
risk to the proof.

### 1.3 Model of the implementation

`crates/fastbool/src/projection.rs` and `forward.rs` (read only) match the
model below. Each group has its own cores at every level. Core `l` maps
`c_{l-1}` channels (1 for `l = 0`) times `d_l` address digits to `c_l`
channels. The first core reads the fastest digits. The same field source
feeds every group. `check_norms` accepts group `g` iff the sum of the squares
of its 40 centered outputs is at most `cap`. So stage `i` has fan-in
`f_0 = 2^{e_0}` and `f_i = 43 * 2^{e_i}` for `i ≥ 1`, where `e` is
`radix_exponents`.

The theorems below quantify over every re-indexing with these fan-ins (or
smaller), so they cover the implementation's digit order without encoding it.
The randomness is ideal: i.i.d. ternary entries, as in the Aerie development.
The AES-CTR sampler is outside the model.

### 1.4 State of the branch

* Pushed on `grid-certificate-timing` before this plan: `de80e78` (GridCheck
  prototype and generator) and `3a67026` (axiom audit, timing script,
  certificate note).
* I made no Lean edits and have nothing uncommitted.
* The macpro checkout `~/Documents/Lean/projection-certificates` is at
  `de80e78` with uncommitted edits to four test certificates and the
  generator (left by the earlier timing session). Briefs must not use or
  modify it. `scripts/macpro_check.sh` only reads its `.lake/packages` and
  clones its `.lake/build`.

## 2. Target theorem statements

Namespace `ProjectionCertificates.FastBool`, with `open MultiStage` and
`open scoped ENNReal NNReal`. Statement text is frozen: a brief may add
helper lemmas but must not change these names, binders or types. Proofs are
free.

### 2.1 Model (`ProjectionCertificates/FastBool/Model.lean`, brief B1)

```lean
import ProjectionCertificates.MultiStage.Branch
import ProjectionCertificates.MultiStage.Compose.Domination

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
    MultiStage.ctr p (srcTable sh s) = srcTable sh s
theorem sqNorm_srcTable {n p : ℕ} (sh : ChainShape n) (s : Fin n → ZMod p) :
    sqNorm (srcTable sh s) = centeredSqNorm s
theorem chain_modOf (p : ℕ) {n : ℕ} (sh : ChainShape n) : ModOf p (chain p sh) (chainInt sh)
theorem eventProbability_piPMF_forall {β : Type*} {g : ℕ} (P : PMF β) (E : β → Prop) :
    eventProbability (piPMF fun _ : Fin g => P) (fun y => ∀ i, E (y i)) =
      eventProbability P E ^ g
theorem eventProbability_piPMF_exists_le {β : Type*} {g : ℕ} (P : PMF β) (E : β → Prop) :
    eventProbability (piPMF fun _ : Fin g => P) (fun y => ∃ i, E (y i)) ≤
      g * eventProbability P E
theorem centeredSqNorm_le_of_binary {n p : ℕ} (hp : 2 < p) (s : Fin n → ZMod p)
    (hs : ∀ i, s i = 0 ∨ s i = 1) : centeredSqNorm s ≤ n
```

### 2.2 Parameters (`ProjectionCertificates/FastBool/Params.lean`, brief B4)

```lean
import ProjectionCertificates.MultiStage.Lemmas.Moments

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
  [15,5,4,3,3], [16,5,4,3,3], [16,6,4,3,3], [17,6,4,3,3], [17,6,4,3,4]]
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

-- Kernel checks, each by `decide +kernel` on a Boolean over `List.range' 20 15`
-- followed by an extraction lemma. Hypothesis form: `(hk : 20 ≤ k ∧ k ≤ 34)`.
theorem sqrtCap_spec {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    sqrtCap k ^ 2 ≤ cap k ∧ cap k < (sqrtCap k + 1) ^ 2
theorem Q0_spec {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) : (cap k + 1) * 2 ^ 45 ≤ Q0 k * etaIndex
theorem noOverflow_p64 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (i : Fin 5) :
    fanIn k i * (tau k i.castSucc - 1) ≤ (p64 - 1) / 2
theorem noOverflow_p128 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (i : Fin 5) :
    fanIn k i * (tau k i.castSucc - 1) ≤ (p128 - 1) / 2
/-- Completeness at moment order 20: `4 · 2^40 · n^20 · ∏ᵢ chiSquareMoment cᵢ 20 ≤ 2^100 · C^20`. -/
theorem honest_moment {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    4 * 2 ^ 40 * (2 ^ k) ^ 20 * (chiSquareMoment 43 20 ^ 4 * chiSquareMoment 40 20) ≤
      2 ^ 100 * cap k ^ 20
/-- The integer-lift condition `Q0 + √(n Q0) < p`, as integers. -/
theorem lift_p64 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p64 ∧ 2 ^ k * Q0 k < (p64 - Q0 k) ^ 2
theorem lift_p128 {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p128 ∧ 2 ^ k * Q0 k < (p128 - Q0 k) ^ 2
```

### 2.3 Generic soundness (`ProjectionCertificates/FastBool/Soundness.lean`, brief B2)

```lean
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
      eventProbability (mulLaw D40 (iidProd D43 4)) (· < η) + collapseEps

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
      (eventProbability (mulLaw D40 (iidProd D43 4)) (· < η) + collapseEps) ^ 4
```

### 2.4 Generic completeness (`ProjectionCertificates/FastBool/Completeness.lean`, brief B3)

```lean
/-- The `t`-th moment constant of one chain: `∏ᵢ (cᵢ / 2)_t` over the five stage widths. -/
noncomputable def chainMoment (t : ℕ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) ^ (5 * t) * ((chiSquareMoment 43 t : ℝ≥0∞) ^ 4 * chiSquareMoment 40 t)

theorem chainInt_momentBound {n : ℕ} (sh : ChainShape n) (t : ℕ) :
    MomentBound (chainInt sh) t (chainMoment t)

theorem projection_reject_le {n : ℕ} (p C H t : ℕ) (sh : ChainShape n) (s : Fin n → ZMod p)
    (hs : centeredSqNorm s ≤ H) :
    eventProbability (projection p sh s) (fun y => ¬ Accept p C y) ≤
      4 * (chainMoment t * (H : ℝ≥0∞) ^ t / (C : ℝ≥0∞) ^ t)
```

### 2.5 End-to-end theorems (`ProjectionCertificates/FastBool/Main.lean`, brief B5)

```lean
theorem fastbool_p64_sound {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (hsh : ∀ i, sh.f i ≤ fanIn k i) (s : Fin (2 ^ k) → ZMod p64)
    (hs : Q0 k ≤ centeredSqNorm s) :
    eventProbability (projection p64 sh s) (Accept p64 (cap k)) ≤ (2⁻¹ : ℝ≥0∞) ^ 136
theorem fastbool_p128_sound {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (hsh : ∀ i, sh.f i ≤ fanIn k i) (s : Fin (2 ^ k) → ZMod p128)
    (hs : Q0 k ≤ centeredSqNorm s) :
    eventProbability (projection p128 sh s) (Accept p128 (cap k)) ≤ (2⁻¹ : ℝ≥0∞) ^ 136

theorem fastbool_p64_complete {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (s : Fin (2 ^ k) → ZMod p64) (hs : centeredSqNorm s ≤ 2 ^ k) :
    eventProbability (projection p64 sh s) (fun y => ¬ Accept p64 (cap k) y) ≤ (2⁻¹ : ℝ≥0∞) ^ 40
theorem fastbool_p128_complete {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) (sh : ChainShape (2 ^ k))
    (s : Fin (2 ^ k) → ZMod p128) (hs : centeredSqNorm s ≤ 2 ^ k) :
    eventProbability (projection p128 sh s) (fun y => ¬ Accept p128 (cap k) y) ≤ (2⁻¹ : ℝ≥0∞) ^ 40

theorem fastbool_p64_lift {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p64 ∧ 2 ^ k * Q0 k < (p64 - Q0 k) ^ 2
theorem fastbool_p128_lift {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    Q0 k < p128 ∧ 2 ^ k * Q0 k < (p128 - Q0 k) ^ 2
/-- The same condition over the reals. -/
theorem fastbool_p64_lift_real {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    (Q0 k : ℝ) + Real.sqrt (2 ^ k * Q0 k) < p64
theorem fastbool_p128_lift_real {k : ℕ} (hk : 20 ≤ k ∧ k ≤ 34) :
    (Q0 k : ℝ) + Real.sqrt (2 ^ k * Q0 k) < p128
```

Completeness needs no fan-in hypothesis: the moment bound holds for every
re-indexing. A binary source satisfies `hs` by `centeredSqNorm_le_of_binary`
(both primes exceed 2).

## 3. Lemma dependency graph

Legend: **exists** (name, file), **adapt** (copy and generalize; the Aerie
originals are `private`, so copy them into the new file rather than editing
`Aerie/`), **new**. Effort is worker time.

```
Seg58.certificate (B0) ─────────────────────────────────────────┐
Params checks (B4) ──────────────────────────────────────────────┤
Model (B1) ──┬── Soundness (B2) ── projection_accept_le ─────────┼── Main (B5)
             └── Completeness (B3) ── projection_reject_le ──────┘
```

### B0: Seg58 in the library

| Lemma | Status |
|---|---|
| `Seg58.certificate` | exists in `Tests/FastBoolTiming/Seg58.lean`; regenerate at a library path |
| `smallBallBound_le_cdf_of_check`, `eventProbability_mulLaw_iidProd_four`, `budget_of_nat` | exist, `Certificates/Families/FastBool/GridCheck.lean` |

Effort: 0.5 h. Kernel: 16 s, 6.4 GB.

### B1: Model

| Lemma | Status |
|---|---|
| `ctr_srcTable` | new; from `centeredMod`'s definition and `ZMod.coe_valMinAbs` |
| `sqNorm_srcTable` | new; `Equiv.sum_comp` on `sh.e₀`, as in `sqNorm_reshape` (`MultiStage/Table.lean`) |
| `chain_modOf` | adapt `normCheck_modOf` (`Aerie/NormCheck.lean`): `ModOf.stage`, `ModOf.ofFun`, `ModOf.andThen` (`MultiStage/Stage.lean`), `ctr_reshape` |
| `eventProbability_piPMF_forall` | new; induct on `g` with `piPMF`'s definition, or use `piPMF_apply` / `expectation_piPMF_prod` (`MultiStage/Branch.lean`) with indicators |
| `eventProbability_piPMF_exists_le` | new; union bound plus coordinate marginal of `piPMF`, or `1 - (1 - r)^g ≤ g r` from the previous lemma |
| `centeredSqNorm_le_of_binary` | new; `ZMod.valMinAbs` of `0` and `1` for `p > 2` |

Effort: 2-3 h.

### B2: Soundness

| Lemma | Status |
|---|---|
| `stage_support_witness`, `stage_support_zero`, `isSmall_ctr`, `stage_integer_collapse_le` | adapt (copy) from `Aerie/NormCheck.lean` |
| `extendBranch`, `reshapeBranch`, their marginal lemmas | adapt (copy) |
| `ChainInvariant Q p τ s σ D` | adapt `BranchInvariant`: survival bound `σ : ℝ≥0∞` and comparison law `D : PMF ℚ≥0` become parameters instead of `(1 - 2^-c)^L` and `iidProd D L` |
| `chainInvariant_initial` | adapt `branchInvariant_initial` with `σ = 1`, `D = PMF.pure 1` |
| `chainInvariant_extend` | adapt `branchInvariant_extend`: stage with `c` rows and law `Dc` gives `σ * (1 - (1/2)^c)` and `mulLaw D Dc` (from `StochGe.bind_mul`, `stage_stochGe`, `stage_collapse_le`, `ctr_mul_eq_mul_ctr`) |
| `chainInvariant_reshape` | adapt `branchInvariant_reshape` |
| `chain_law` | adapt `normBranch_law`: five extensions, four re-indexings; `σ = (1 - 2^-43)^4 (1 - 2^-40)`; law rewritten to `mulLaw D40 (iidProd D43 4)` with `mulLaw_comm`, `mulLaw_assoc`, `iidProd` (`MultiStage/Compose/Domination.lean`) |
| accepted ⇒ small at `τ 5` | adapt `normAccept_isSmall`, using `hcap` |
| ratio below `η` | adapt `acceptance_ratio_lt` |
| `chain_accept_le` | new composition: accepted and flag false ⇒ ratio `< η`; flag true has probability `≤ 1 - σ = collapseEps`; `StochGe.eventProbability_lt_le`, `eventProbability_le_add`, `eventProbability_mono_of_support` |
| `projection_accept_le` | new: `eventProbability_piPMF_forall`, `ctr_srcTable`, `sqNorm_srcTable`, `pow_le_pow_left` |

Effort: 4-8 h. This is the critical path.

### B3: Completeness

| Lemma | Status |
|---|---|
| `chainInt_momentBound` | adapt `normBranchInt_momentBound` (`Aerie/Main.lean`): `MomentBound.stage` with `ternary_symmetric`, `ternary_momentDominated`; `MomentBound.ofFun` with `sqNorm_reshape`; `MomentBound.andThen` |
| per-chain reject bound | adapt `normCheck_reject_le` (`Aerie/Main.lean`): `chain_modOf`, `sqNorm_ctr_le`, `MomentBound.tail_le` |
| `projection_reject_le` | new: `eventProbability_piPMF_exists_le`, `ctr_srcTable`, `sqNorm_srcTable` |

Effort: 2-3 h.

### B4: Parameters

All new and computational. Each check is a Boolean function over
`List.range' 20 15` proved by `decide +kernel`, plus an extraction lemma for
`20 ≤ k ∧ k ≤ 34`. The numbers are at most about 1,300 bits (`cap^20`).
Effort: 1-2 h. Kernel: seconds.

### B5: Assembly

| Lemma | Status |
|---|---|
| `fastbool_p{64,128}_sound` | new: `projection_accept_le` with `τ = tau k`, `hfan` from `hsh` and `noOverflow_*`, `hcap` from `sqrtCap_spec`, `hη` from `Q0_spec` and `Seg58.eta`, `Seg58.certificate`, `Seg58.collapseEps = collapseEps` (both definitions have the same body; `rfl` or `unfold`) |
| `fastbool_p{64,128}_complete` | new: `projection_reject_le` at `t = 20`, `H = 2^k`, then `honest_moment` turned into `ℝ≥0∞` as in `budget_of_nat` |
| `fastbool_p{64,128}_lift`, `_lift_real` | new: from `lift_*`; the real form by `Real.sqrt_lt'` and casting |
| axiom audit module | new, as `Tests/AerieAxioms.lean` |

Effort: 2-3 h.

### B6 (optional): field-level model

A kernel `chainField p sh : (Fin n → ZMod p) → PMF (Matrix (Fin 40) (Fin (sh.F 4)) (ZMod p))`
whose stages multiply by `(A.map (Int.cast))` in `ZMod p`, and

```lean
theorem chainField_map_valMinAbs [NeZero p] (sh : ChainShape n) (s : Fin n → ZMod p) :
    (chainField p sh s).map (Matrix.map · ZMod.valMinAbs) = chain p sh (srcTable sh s)
```

It lets the paper describe the model entirely in `F_p`. The main theorems do
not need it, because `stageMod` already computes in centered representatives.
Effort: 3-5 h.

## 4. Dispatch briefs

### 4.1 Layout and common checks

* Each brief runs in its own laptop worktree, cut from the tip of
  `origin/grid-certificate-timing` after its dependencies are pushed, for
  example `git -C ~/Documents/Lean/projection-certificates worktree add
  ~/Documents/Lean/projection-certificates-worktrees/B2 -b fastbool/B2
  origin/grid-certificate-timing`. Workers edit only on the laptop.
* Builds run on macpro through `sh scripts/macpro_check.sh NAME TARGET...`.
  It copies the worktree to
  `macpro:~/Documents/Lean/projection-certificates-worktrees/NAME`, links the
  main macpro checkout's `.lake/packages`, clones its `.lake/build` on first
  use, and runs `lake build` with `LEAN_NUM_THREADS=4` under
  `/usr/bin/lockf /tmp/projection-certificates-build.lock`, so builds from
  parallel workers run one at a time. I tested it on `GridCheck`: 6 s,
  0.8 GB. Lake 5.0 has no `-j` flag, so each build can still run several
  `lean` processes in parallel when independent modules change; with one
  new module per brief this does not happen.
* Each new Lean file ends with an axiom audit for its main declarations, in
  the form already used by `Seg58.lean`:

  ```lean
  open Lean in
  run_cmd do
    let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
    for decl in #[``name₁, ``name₂] do
      for ax in ← collectAxioms decl do
        unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"
  ```

  Building the module therefore runs the audit.

Common checks for a brief with owned files `$OWNED` (space-separated) and
build target `$MOD`, run from the worktree root. Every one must exit 0:

```sh
# 1. Build and axiom audit on macpro.
sh scripts/macpro_check.sh $BRIEF $MOD
# 2. No sorry, admit or native_decide in owned Lean files (backquoted mentions in comments are allowed).
! grep -nE '(^|[^`[:alnum:]_.])(sorry|admit)([^`[:alnum:]_]|$)|(^|[^`])native_decide' $OWNED_LEAN
# 3. Only owned files changed.
test -z "$(git status --porcelain --untracked-files=all | cut -c4- | grep -vxF $(for f in $OWNED; do printf -- '-e %s ' "$f"; done))"
# 4. The audit block is present.
for f in $OWNED_LEAN; do grep -q collectAxioms "$f" || exit 1; done
```

### 4.2 Briefs

| Brief | Owned files | Frozen statements | Build target | Depends on | Model, effort |
|---|---|---|---|---|---|
| B0 Seg58 | `ProjectionCertificates/Certificates/Families/FastBool/Seg58.lean` (generated) | `Seg58.certificate` as now | `ProjectionCertificates.Certificates.Families.FastBool.Seg58` | none | the coordinator can do it by hand; 0.5 h |
| B1 Model | `ProjectionCertificates/FastBool/Model.lean` | Section 2.1 | `ProjectionCertificates.FastBool.Model` | none | gpt-6.2-sol high; 2-3 h |
| B4 Params | `ProjectionCertificates/FastBool/Params.lean` | Section 2.2 | `ProjectionCertificates.FastBool.Params` | none | gpt-6.2-sol high; 1-2 h |
| B2 Soundness | `ProjectionCertificates/FastBool/Soundness.lean` | Section 2.3 | `ProjectionCertificates.FastBool.Soundness` | B1 | gpt-6.2-sol high; 4-8 h |
| B3 Completeness | `ProjectionCertificates/FastBool/Completeness.lean` | Section 2.4 | `ProjectionCertificates.FastBool.Completeness` | B1 | gpt-6.2-sol high; 2-3 h |
| B5 Assembly | `ProjectionCertificates/FastBool/Main.lean`, `ProjectionCertificates/Tests/FastBoolAxioms.lean`, `lakefile.toml`, `README.md`, `scripts/fastbool-certificate.md` | Section 2.5 | `ProjectionCertificates.Tests.FastBoolAxioms`, then plain `lake build` (default targets) | B0-B4 | gpt-6.2-sol high; 2-3 h |
| B6 Field model (optional) | `ProjectionCertificates/FastBool/FieldModel.lean` | Section 3, B6 | `ProjectionCertificates.FastBool.FieldModel` | B1 | gpt-6.2-sol high; 3-5 h |

Brief-specific notes:

* **B0.** Run `python3 scripts/fastbool_certificate.py --segments
  '[[0.03,0.35,"mul",1.4],[0.35,0.9,"add",0.03],[0.9,7.5,"mul",1.15],[7.5,10,"add",0.12]]'
  --emit ProjectionCertificates/Certificates/Families/FastBool/Seg58.lean
  --namespace Seg58`. Leave `Tests/FastBoolTiming/` and the generator
  unchanged. Extra check: `/usr/bin/time -l` in the build output reports a
  maximum resident set size below 10 GB (expected 6.4 GB).
* **B1.** The definitions are frozen verbatim. Do not change `ChainShape`'s
  field order: B2-B6 refer to it.
* **B4.** Do not use `Nat.sqrt` in kernel checks; `sqrtCapTable` carries the
  square roots and `sqrtCap_spec` checks them. Extra check: the tables match
  the JSON files: `python3 -c` script that loads
  `~/Documents/SNARKs/fast-bool/params/{p64,p128}/n{20..34}.json` and compares
  `cap` and `radix_exponents` with the Lean lists (grep the lists out of the
  file). The fast-bool repository is read only.
* **B2.** Copy the Aerie private lemmas into `Soundness.lean` as `private`
  declarations; do not edit `Aerie/`. The proof must not assume any bound on
  the source beyond `hS`. Do not add hypotheses to the frozen statements.
* **B3.** Uses `chain_modOf` and `eventProbability_piPMF_exists_le` from B1.
* **B5.** Add `ProjectionCertificates.Tests.FastBoolAxioms` to
  `defaultTargets` in `lakefile.toml` (the repository has no root module).
  The axiom test lists all eight end-to-end
  theorems. Update the README's main-theorems section and
  `scripts/fastbool-certificate.md` (replace "steps 3 and 4 not yet written"
  with the theorem names and hypotheses, and add the Q0 table of Section 6).
  Extra check: `sh scripts/macpro_check.sh B5` with no target builds the
  default targets (both axiom audits and the Aerie constants).

### 4.3 Order

```
wave 1 (parallel):  B0, B1, B4
wave 2 (parallel):  B2, B3, (B6)       each cut after B1 is pushed
wave 3:             B5                 cut after B0, B2, B3, B4 are pushed
```

After each pass: review the diff, rebase onto the branch tip if needed (the
owned files never overlap, so rebases are clean), rerun the checks, push to
`grid-certificate-timing`. After B5 passes and the default build and axiom
audit are green, fast-forward `main` to `grid-certificate-timing` and push
`main` (the author's standing rule for this repository: commit and push to
main, no PRs).

## 5. Risks

1. **Unbounded source (soundness).** Low risk. The argument in Section 1.1 is
   the one Aerie's `normCheck_accept_le_comparison` already proves for an
   arbitrary integer table; B2 only changes the stage widths, removes the
   branch sum and moves the last collapse into the flag. If B2 nevertheless
   gets stuck, the fallback statement adds `(hbound : ∀ i, (s i).valMinAbs.natAbs < tau k 0)`
   (source entries small at the first threshold), which makes the first-stage
   collapse case vacuous. I do not expect to need it, and the paper should not
   use it without saying so.
2. **Completeness.** Low risk: every ingredient exists and Aerie used the same
   pattern. The only new piece is the union bound over four groups. Fallback
   if the union bound in `ℝ≥0∞` is awkward: state completeness per group (one
   chain rejects with probability at most `2^-42`), which still implies the
   4-group bound on paper; the parameters already give `4 · 2^-42 = 2^-40`.
3. **The bounds are `≤`, not `<`.** The Seg58 budget certifies 136.000 bits
   and the completeness check passes at 40.0000 bits. The paper should say
   "at most 2^-136" and "at most 2^-40".
4. **Q0 changes.** With Seg58's `η ≈ 3256.27`, `Q0(n) ≈ 2^35 · (n / 2^20)`,
   two bits below the `source_threshold` in the parameter files (those use
   the paper's `rho ≈ 812`). Any `Q0' ≥ Q0` also works, and the lift check
   holds with either value, so the paper can quote either one as long as it
   quotes the same one everywhere.
5. **Model scope.** The randomness is ideal i.i.d. ternary cores; the AES-CTR
   and SHAKE sampler is outside the model. The re-indexings are arbitrary
   equivalences with the implementation's fan-ins, which covers the
   implementation's layout; B6 is the optional step that restates the chain
   over `ZMod p` matrices.
6. **macpro resources.** Only B0 is heavy (16 s, 6.4 GB). The other kernel
   checks involve numbers below about 2,000 bits. The build lock keeps
   parallel workers from overlapping; other users' jobs (fast-bool
   benchmarks) can still slow builds down.
7. **Generated names.** `Seg58.collapseEps` and `FastBool.collapseEps` are
   separate definitions with the same body. If `rfl` fails, B5 proves their
   equality by `unfold` and `rfl`; changing the generator is not needed.

## 6. Numbers

`η = 114569963854888960 / 2^45 ≈ 3256.274` (Seg58).
`Q0(n) = ⌈(C(n) + 1) / η⌉`, the same for both primes. Lift margin is
`log2 p - log2(Q0 + √(n Q0))`. Overflow margin is the smallest
`log2(((p-1)/2) / (f_i (τ_i - 1)))` over the five stages.

| log2 n | C(n) | Q0(n) | log2 Q0 | fan-ins | lift margin p64 / p128 (bits) | overflow margin p64 / p128 (bits) |
|---:|---:|---:|---:|---|---:|---:|
| 20 | 111789273740375 | 34330423704 | 34.999 | 1024, 344, 344, 172, 172 | 29.0 / 93.0 | 24.7 / 88.7 |
| 21 | 223578547480749 | 68660847407 | 35.999 | 2048, 344, 344, 172, 172 | 28.0 / 92.0 | 23.2 / 87.2 |
| 22 | 447157094961498 | 137321694814 | 36.999 | 2048, 344, 344, 172, 344 | 27.0 / 91.0 | 22.7 / 86.7 |
| 23 | 894314189922996 | 274643389628 | 37.999 | 4096, 344, 344, 172, 344 | 26.0 / 90.0 | 21.2 / 85.2 |
| 24 | 1788628379845992 | 549286779255 | 38.999 | 4096, 688, 344, 172, 344 | 25.0 / 89.0 | 20.7 / 84.7 |
| 25 | 3577256759691983 | 1098573558509 | 39.999 | 8192, 688, 344, 172, 344 | 24.0 / 88.0 | 19.2 / 83.2 |
| 26 | 7154513519383966 | 2197147117018 | 40.999 | 8192, 688, 344, 344, 344 | 23.0 / 87.0 | 18.7 / 82.7 |
| 27 | 14309027038767932 | 4394294234036 | 41.999 | 16384, 688, 344, 344, 344 | 22.0 / 86.0 | 17.2 / 81.2 |
| 28 | 28618054077535863 | 8788588468071 | 42.999 | 16384, 1376, 344, 344, 344 | 21.0 / 85.0 | 16.7 / 80.7 |
| 29 | 57236108155071725 | 17577176936142 | 43.999 | 32768, 1376, 344, 344, 344 | 20.0 / 84.0 | 15.2 / 79.2 |
| 30 | 114472216310143449 | 35154353872283 | 44.999 | 32768, 1376, 688, 344, 344 | 19.0 / 83.0 | 14.7 / 78.7 |
| 31 | 228944432620286897 | 70308707744565 | 45.999 | 65536, 1376, 688, 344, 344 | 18.0 / 82.0 | 13.2 / 77.2 |
| 32 | 457888865240573794 | 140617415489129 | 46.999 | 65536, 2752, 688, 344, 344 | 17.0 / 81.0 | 12.7 / 76.7 |
| 33 | 915777730481147587 | 281234830978258 | 47.999 | 131072, 2752, 688, 344, 344 | 16.0 / 80.0 | 11.2 / 75.2 |
| 34 | 1831555460962295174 | 562469661956516 | 48.999 | 131072, 2752, 688, 344, 688 | 15.0 / 79.0 | 10.7 / 74.7 |

I computed this table in Python with exact integers from the JSON files; B4
re-checks every row in the kernel.

## 7. Effort

| Brief | Worker time |
|---|---:|
| B0 | 0.5 h |
| B1 | 2-3 h |
| B4 | 1-2 h |
| B2 | 4-8 h |
| B3 | 2-3 h |
| B5 | 2-3 h |
| B6 (optional) | 3-5 h |

Total without B6: 12-20 worker hours. The critical path is B1, then B2, then
B5: 8-14 hours of wall-clock time with waves 1 and 2 run in parallel, plus
review and rebuild time between waves.
