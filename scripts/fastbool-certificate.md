# FastBool projection certificate under K = 21/40, t = 3

This note says which numbers the Lean composition of this repository needs to
prove FastBool's projection soundness at `2^-136`, how
`scripts/fastbool_certificate.py` computes them, and what the kernel evaluates.
The generic checker is
`ProjectionCertificates/Certificates/Families/FastBool/GridCheck.lean`; each
generated certificate file proves one theorem `certificate`.

## Geometry and the composition

FastBool projects the source `S` with `g = 4` independent groups. Each group is
a chain of five ternary stages with output widths `(43, 43, 43, 43, 40)`,
computed modulo `p = 2^64 - 59`. The verifier reveals every final coordinate
and accepts only if each group's centered integer energy is at most the honest
cap `C`. The source threshold is `Q0 = (C + 1) / eta`.

The Aerie proof (`Aerie/NormCheck.lean`) supplies every step except the last
two below, and the last two are short.

1. One group runs as an integer chain together with a collapse flag, as in
   `BranchInvariant`. Stage `i` collapses its input with probability at most
   `(1/2)^(c_i)` (`stage_collapse_le`), so the flag stays false with
   probability at least `(1 - 2^-43)^4 (1 - 2^-40)`. While the flag is false,
   the fan-in bound (`ctr_mul_eq_mul_ctr`) makes the centered output equal to
   the integer output.
2. `stage_stochGe` and `StochGe.bind_mul` make the energy ratio of the integer
   chain stochastically at least `mulLaw D40 (iidProd D43 4)`, where `Dc` is
   any law with `smallBallBound 3 (21/40) c <= cdf Dc`.
3. An accepted group has energy at most `C`, so if its flag is false its ratio
   is at most `C / |S|^2 < eta`. Hence
   `P(group accepts) <= P(Z1 Z2 Z3 Z4 Z5 < eta) + eps`, with
   `Z1..Z4 ~ D43`, `Z5 ~ D40` independent and
   `eps = 1 - (1 - 2^-43)^4 (1 - 2^-40)`.
4. The groups use independent matrices on the same source, so
   `P(accept) <= (P(Z1...Z5 < eta) + eps)^4`.

Aerie's `ComparisonData` does not fit FastBool: it has a branch law, a sum of
`g` branches and a shared final stage. FastBool has no sum and no shared stage,
and its two stage widths differ. The certificate is therefore simpler than
Aerie's: two stage laws, one threshold and one inequality.

## The per-stage comparison law

Under `MGFConstant 3 (21/40)`, one `c`-row stage has
`P(ratio <= u) <= min(1, (21/40)^c e^(3u))`. The tightest comparison law is
therefore an atom of mass `(21/40)^c` at `0` plus a continuous part on
`[0, u_max]`, with `u_max = c ln(40/21) / 3` (9.236 for `c = 43`, 8.591 for
`c = 40`).

`Dc` is a `FiniteLaw` read with unit `2^-9`. Every positive atom index is a
multiple of `8`, so atoms are at least `1/64` apart. The mass below each atom
`k` is `ceil(2^d (21/40)^c (E / 2^79)^(k/8))`, where `E / 2^79` is the upper
bound on `exp(3/64)` from `Real.exp_bound'` with 14 terms. The masses are
natural numbers with total `2^56`. Rounding each draw down to the atom below
can only increase the failure probability, so the certificate is sound for any
choice of atoms. The choice only affects how large `eta` can be.

The failure event at `2^-34` per group is dominated by one factor near
`eta / (product of the other four)`, about 0.45 to 0.7, while the other four sit
near their maxima. The generator therefore places atoms in segments: fine
spacing on `[0.35, 0.9]` and near the top, and geometric spacing elsewhere. A
geometric grid with the same `eta` needs about twice as many atoms.

## What the kernel evaluates

All checks use `decide +kernel`. None uses `native_decide`, and each generated
file checks that `certificate` depends only on `propext`, `Classical.choice`
and `Quot.sound`.

1. The total mass of `D43` and of `D40`.
2. `smallBallCheck`: for each atom, the mass below it (a list sum) and the
   inequality `21^c E^(k/8) 2^56 <= massBelow k * 40^c * 2^(79 k/8)`. The
   largest power `E^(k/8)` has about 47,000 bits.
3. `pairLaw D43`: the product of two draws, one atom per unordered pair of
   atoms, merged and sorted (`FiniteLaw.mergedPairs`), and a check that it is
   sorted.
4. `failNum D43 D40 etaIndex`: for each atom `z` of `D40`, one pass of
   `FiniteLaw.pairMass` over `pairLaw D43` with itself, counting pairs with
   `z * v * w < etaIndex`. This costs about `2 * |pairLaw D43| * |D40|` steps
   and dominates the check.
5. One inequality `(failNum + epsNum)^4 * 2^136 <= (2^280)^4` between
   natural numbers of about 1,100 bits.

Soundness of these checks is proved in `GridCheck.lean`
(`smallBallBound_le_cdf_of_check`, `eventProbability_mulLaw_iidProd_four`,
`budget_of_nat`). The geometric-grid checker of the plan is not needed: the
`FiniteLaw` atoms can sit at arbitrary integer multiples of the unit, so the
laws stay small.

## Results

`C = 14309027038767932` is the paper's honest cap for this geometry
(`dense160-frontier.json`). It does not depend on `K` or `t`.

| Route | eta (rho) | Q0 / 2^27 | norm slack |
|---|---:|---:|---:|
| Paper: K = 681/1250, t = 2.5123, R = 33/32, no collapse term | 812.2 | 131,261 | 362 |
| K = 21/40, t = 3, fine geometric grid (R = 257/256), with collapse term | 3436.6 | 31,022 | 176 |
| K = 21/40, t = 3, same, without collapse term | 3477.0 | 30,662 | 175 |

The generator reproduces the paper's `rho = 812.2` (exponent 1344) with the
paper's constants, which checks the reference computation.

Smallest widths that reach `2^-136` (geometric reference, `R = 33/32`, with the
collapse term for K = 21/40):

| Family (4 groups) | K = 21/40, t = 3 | Paper constants |
|---|---|---|
| uniform `(c,c,c,c,c)` | `c = 40` (160 rows per layer) | `c = 42` (168) |
| `(43,43,43,43,c)` | `c = 37` (148 rows in the last layer) | `c = 40` (160) |
| `(c,c,c,c,40)` | `c = 40` | `c = 43` |

The single-layer atom barrier is `4c >= 136 / log2(40/21) = 146.3`, so 147
rows. With five layers the atoms of all layers and the collapse term share the
budget, so the smallest last layer is 148 rows and the smallest uniform layer
is 160 rows.

## Kernel timings

`scripts/fastbool_timing.sh` regenerates each certificate and times
`lake env lean` on it with `/usr/bin/time -l` at `LEAN_NUM_THREADS=4`. The
numbers below come from macpro (64 GB) on 2026-12-02, while other sessions ran
cargo builds. The load column gives the 1, 5 and 15 minute load averages just
before each run. `ImportOnly` imports `GridCheck` and nothing else, so its
time is the fixed cost of loading Mathlib.

| File | Atoms (D43 / D40) | Pairs in `pairLaw D43` | Pair steps | eta | Q0 / 2^27 | Wall | Max RSS | Load |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| ImportOnly | | | | | | 4.6 s | 2.9 GB | 14.7 / 15.2 / 12.2 |
| Ratio110 (geometric, R = 1.1) | 53 / 53 | 1,182 | 125k | 2616 | 40,754 | 14.8 s | 5.5 GB | 18.2 / 15.9 / 12.4 |
| Seg58 (segments) | 58 / 52 | 1,545 | 161k | 3256 | 32,740 | 16.3 s | 6.4 GB | 22.2 / 16.9 / 12.9 |
| Seg104 (segments) | 104 / 93 | 4,859 | 904k | 3370 | 31,639 | 102.7 s | 22.9 GB | 18.7 / 16.0 / 12.5 |
| Ratio101 (geometric, R = 1.01) | 279 / 272 | 24,467 | 13.3M | 3349 | 31,837 | killed at 309 s | 36.7 GB | 14.6 / 15.9 / 12.9 |

Kernel memory grows roughly linearly with the pair steps, about 22 KB per
step above the import cost, so `Ratio101` would need about 300 GB. I stopped
it at 36.7 GB to protect the other jobs on the machine. `Seg58` is the recommended certificate:
it checks in 16 s and gives up only 5% of the fine-grid `eta`.
