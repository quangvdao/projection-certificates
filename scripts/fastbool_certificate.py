#!/usr/bin/env python3
"""Generate the FastBool projection-soundness certificate for the Lean kernel.

FastBool projects the source with g = 4 independent groups. Each group is a
chain of ternary stages with output widths (43, 43, 43, 43, 40), and the
verifier accepts only if every group's final energy is at most the honest cap
C. This script computes, with exact integers, the numbers that the Lean
composition of this repository needs for that geometry under the constants it
already proves: `EntryLaw.ternary` satisfies `MGFConstant 3 (21/40)`, so one
stage with c rows has

    P(|Y|^2 <= u |X|^2) <= min(1, (21/40)^c * exp(3 u))      (smallBallBound)

and a stage modulo p collapses its input with probability at most (1/2)^c
(`stage_collapse_le`).

The certificate (see `scripts/fastbool-certificate.md` for the derivation):

* `stage43`, `stage40`: finite laws on multiples of `UNIT`, one per width,
  whose distribution functions lie above `smallBallBound 3 (21/40) c` at every
  atom. The kernel checks this with one rational upper bound on
  exp(3 * STEP * UNIT).
* `eta`: a threshold. The per-group failure probability is
      f = P(Z1 Z2 Z3 Z4 Z5 < eta) + eps,
  with Z1..Z4 drawn from stage43, Z5 from stage40, independently, and
      eps = 1 - (1 - 2^-43)^4 (1 - 2^-40)
  the collapse term. The kernel evaluates P(...) exactly as a ratio of natural
  numbers and checks f^4 <= 2^-136.
* The source threshold is then Q0 = (C + 1) / eta.

Floating point is used only to choose grids and to print summaries; every
reported certificate is checked with integers.
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(0)

# Constants proved in Lean.
K = Fraction(21, 40)
T = 3
GROUPS = 4
WIDTHS = (43, 43, 43, 43, 40)
SECURITY_BITS = 136
# Honest cap per group from the paper's joint moment certificate
# (dense160-frontier.json, geometry 4 x (43,43,43,43,40)). It does not depend
# on K or t.
HONEST_CAP = 14309027038767932
HONEST_ENERGY = 1 << 27
EXP_BITS = 79  # the exponential bound is E / 2^EXP_BITS, as in NormComparison


def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


# ---------------------------------------------------------------------------
# Exponential upper bound in the form Lean proves with `Real.exp_bound'`:
#   exp x <= sum_{i<n} x^i/i! + x^n (n+1) / (n! n)   for 0 <= x <= 1, 0 < n.
# ---------------------------------------------------------------------------

def exp_bound_prime(x: Fraction, n: int) -> Fraction:
    assert 0 <= x <= 1 and n > 0
    total = Fraction(0)
    term = Fraction(1)
    for i in range(n):
        total += term
        term = term * x / (i + 1)
    # term is now x^n / n!
    return total + term * (n + 1) / n


EXP_TERMS = 14  # the `n` of `Real.exp_bound'` in the generated Lean proof


def exp_step_bound(unit: Fraction, step: int, terms: int = EXP_TERMS) -> int:
    """Natural E with exp(3 * step * unit) <= E / 2^EXP_BITS, where the bound
    is the one `Real.exp_bound'` gives with `terms` terms."""
    v = exp_bound_prime(T * step * unit, terms) * (1 << EXP_BITS)
    return ceil_div(v.numerator, v.denominator)


# ---------------------------------------------------------------------------
# Stage laws on a sparse integer grid.
# ---------------------------------------------------------------------------

class GridSpec:
    """Atoms at k * unit, with every positive k a multiple of `step`."""

    def __init__(self, unit_log2: int, step: int):
        self.unit_log2 = unit_log2
        self.unit = Fraction(1, 1 << unit_log2)
        self.step = step
        self.E = exp_step_bound(self.unit, step)

    def bound_num(self, c: int, k: int, d: int) -> tuple[int, int]:
        """(num, den) with (21/40)^c exp(3 k unit) 2^d <= num/den (upper bound)."""
        assert k % self.step == 0
        e = k // self.step
        return 21**c * self.E**e * (1 << d), 40**c * (1 << (EXP_BITS * e))

    def mass_below(self, c: int, k: int, d: int) -> int:
        num, den = self.bound_num(c, k, d)
        return ceil_div(num, den)

    def max_index(self, c: int, d: int) -> int:
        """Largest multiple of step whose bound is at most one."""
        # (21/40)^c exp(3 u) <= 1  <=>  u <= c ln(40/21) / 3; start just below.
        u = c * math.log(40 / 21) / T
        k = int(u / float(self.unit)) // self.step * self.step + 2 * self.step
        while self.mass_below(c, k, d) > (1 << d):
            k -= self.step
        return k


def stage_law(spec: GridSpec, c: int, d: int, ks: list[int]) -> list[tuple[int, int]]:
    """Finite law (atoms (k, m)) with total 2^d and mass below each positive
    atom equal to the rounded-up small-ball bound there."""
    ks = sorted(set(ks))
    assert ks[0] > 0
    below = [spec.mass_below(c, k, d) for k in ks]
    assert below[-1] <= (1 << d)
    atoms = [(0, below[0])]
    for i, k in enumerate(ks):
        nxt = below[i + 1] if i + 1 < len(ks) else (1 << d)
        atoms.append((k, nxt - below[i]))
    assert sum(m for _, m in atoms) == 1 << d
    assert all(m >= 0 for _, m in atoms)
    return atoms


def geometric_indices(spec: GridSpec, c: int, d: int, ratio: float,
                      low: float, top_spacing: float | None = None) -> list[int]:
    """Indices from about low/unit to the largest admissible index, spaced by
    the factor `ratio`, rounded to multiples of the step. If `top_spacing` is
    given, the spacing never exceeds that many units near the top."""
    top = spec.max_index(c, d)
    ks = {top}
    x = float(top)
    while x * float(spec.unit) > low:
        gap = x * (1 - 1 / ratio)
        if top_spacing is not None:
            gap = min(gap, top_spacing)
        x -= gap
        k = int(x) // spec.step * spec.step
        if k <= 0:
            break
        ks.add(k)
    return sorted(ks)


# ---------------------------------------------------------------------------
# The failure probability, exactly.
# ---------------------------------------------------------------------------

def merged_pairs_mul(atoms: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Law of the product of two independent draws (merged by index), sorted."""
    acc: dict[int, int] = {}
    for i, (v, p) in enumerate(atoms):
        acc[v * v] = acc.get(v * v, 0) + p * p
        for w, q in atoms[i + 1:]:
            acc[v * w] = acc.get(v * w, 0) + 2 * p * q
    return sorted(acc.items())


class FailureEvaluator:
    """P(Z1 Z2 Z3 Z4 Z5 < eta) for Z1..Z4 ~ A and Z5 ~ B, as numerator / 2^dens."""

    def __init__(self, law_a, law_b):
        self.pair = merged_pairs_mul(law_a)
        self.keys = [k for k, _ in self.pair]
        cum = [0]
        for _, m in self.pair:
            cum.append(cum[-1] + m)
        self.cum = cum
        self.law_b = law_b
        self.total_pair = cum[-1]

    def count_below(self, n: int) -> int:
        """Numerator of P(Z1..Z5 < n * unit^5) times total masses."""
        total = 0
        keys, cum = self.keys, self.cum
        for z, mz in self.law_b:
            if z == 0:
                total += mz * self.total_pair * self.total_pair
                continue
            s = 0
            for v, mv in self.pair:
                if v == 0:
                    s += mv * self.total_pair
                    continue
                # w with z v w < n  <=>  w < ceil(n / (z v))
                bound = ceil_div(n, z * v)
                j = bisect.bisect_left(keys, bound)
                s += mv * cum[j]
            total += mz * s
        return total


def collapse_eps_num(widths, den_bits: int) -> int:
    """eps * 2^den_bits, exactly, for eps = 1 - prod (1 - 2^-c)."""
    tot = sum(widths)
    assert den_bits >= tot
    survive = 1
    for c in widths:
        survive *= (1 << c) - 1
    return ((1 << tot) - survive) << (den_bits - tot)


def budget_ok(num: int, den_bits: int, groups: int = GROUPS,
              bits: int = SECURITY_BITS) -> bool:
    """(num / 2^den_bits)^groups <= 2^-bits."""
    return num**groups << bits <= 1 << (den_bits * groups)


def max_eta(evalr: FailureEvaluator, den_bits: int, eps_num: int,
            hi: int) -> int:
    """Largest n with budget_ok(count_below(n) + eps_num); 0 if none."""
    if not budget_ok(evalr.count_below(1) + eps_num, den_bits):
        return 0
    lo = 1
    while budget_ok(evalr.count_below(hi) + eps_num, den_bits):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if budget_ok(evalr.count_below(mid) + eps_num, den_bits):
            lo = mid
        else:
            hi = mid
    return lo


# ---------------------------------------------------------------------------
# Paper-style geometric-grid reference (fine grid, no Lean constraints).
# ---------------------------------------------------------------------------

def geometric_reference(widths, eps: Fraction, a: Fraction, r: Fraction,
                        mass_bits: int = 160, groups: int = GROUPS,
                        k_const: Fraction = K, tilt: Fraction = Fraction(T)) -> dict:
    """Largest rho = a^L r^e with (P(prod < rho) + eps)^g <= 2^-136, with every
    stage law rounded down to {0} U {a r^j} and its cdf rounded up to multiples
    of 2^-mass_bits (the construction of dense160_search.py, other constants)."""
    D = 1 << mass_bits
    FPb = 160
    exp_cache: dict[int, int] = {}

    def expgrid(j):
        """2^FPb * exp(tilt a r^j), rounded up, by an integer Taylor sum
        (the method of dense160_search.exp_grid_upper)."""
        if j not in exp_cache:
            x = tilt * a * r**j
            deg = 128
            assert 0 <= x < deg + 2
            xa, xb = x.numerator, x.denominator
            term = total = 1 << FPb
            for k in range(1, deg + 1):
                term = ceil_div(term * xa, xb * k)
                total += term
            omitted = ceil_div(term * xa, xb * (deg + 1))
            exp_cache[j] = total + ceil_div(omitted * xb * (deg + 2), xb * (deg + 2) - xa)
        return exp_cache[j]

    def dist(c):
        p = k_const**c
        def cdf(j):
            return min(D, ceil_div(D * p.numerator * expgrid(j), p.denominator << FPb))
        zero = prev = cdf(0)
        masses = []
        j = 0
        while True:
            cur = cdf(j + 1)
            masses.append(cur - prev)
            if cur == D:
                return zero, masses
            prev = cur
            j += 1

    dists = [dist(c) for c in widths]
    # polynomial product of the positive parts
    poly = [1]
    for _, ms in dists:
        out = [0] * (len(poly) + len(ms) - 1)
        for i, x in enumerate(poly):
            if x:
                for j, y in enumerate(ms):
                    out[i + j] += x * y
        poly = out
    L = len(widths)
    den_bits = mass_bits * L
    positive = math.prod(sum(ms) for _, ms in dists)
    num = (1 << den_bits) - positive
    eps_num = math.ceil(eps * (1 << den_bits))
    e = 0
    for mass in poly:
        if not budget_ok(num + mass + eps_num, den_bits, groups):
            break
        num += mass
        e += 1
    ok = budget_ok(num + eps_num, den_bits, groups)
    rho = a**L * r**e
    return {"ok": ok, "rho": float(rho), "exponent": e,
            "bins": [len(ms) for _, ms in dists],
            "bits": -groups * math.log2((num + eps_num) / (1 << den_bits))}


def eps_fraction(widths) -> Fraction:
    return 1 - math.prod(1 - Fraction(1, 1 << c) for c in widths)


def atom_limit_bits(widths, eps: Fraction, groups=GROUPS) -> float:
    """-log2 of (P(some stage is zero) + eps)^g: the limit as eta -> 0."""
    zero = 1 - math.prod(1 - K**c for c in widths)
    return -groups * math.log2(float(zero + eps))


def scan_widths(groups: int = GROUPS, a: Fraction = Fraction(1, 1024),
                r: Fraction = Fraction(33, 32), with_eps: bool = True,
                k_const: Fraction = K, tilt: Fraction = Fraction(T)) -> list[dict]:
    """Smallest widths that reach 2^-136, by the geometric-grid reference.

    Three families of `groups` x (c1, c1, c1, c1, c5): uniform widths, middle
    width 43 with a varying last width, and last width 40 with a varying middle
    width. `with_eps` adds the collapse term of the modular composition."""
    rows = []
    families = {
        "uniform": [(c,) * 5 for c in range(33, 46)],
        "middle43": [(43,) * 4 + (c,) for c in range(30, 44)],
        "last40": [(c,) * 4 + (40,) for c in range(33, 46)],
    }
    for name, cands in families.items():
        for widths in cands:
            eps = eps_fraction(widths) if with_eps else Fraction(0)
            ref = geometric_reference(widths, eps, a, r, groups=groups,
                                      k_const=k_const, tilt=tilt)
            zero = 1 - math.prod(1 - k_const**c for c in widths)
            rows.append({"family": name, "widths": widths,
                         "min_layer_rows": groups * min(widths),
                         "limit_bits": -groups * math.log2(float(zero + eps)),
                         "ok": ref["ok"] and ref["exponent"] > 0,
                         "rho": ref["rho"] if ref["ok"] else 0.0})
    return rows


# ---------------------------------------------------------------------------
# Building one certificate.
# ---------------------------------------------------------------------------

def segment_indices(spec: GridSpec, c: int, d: int,
                    segments: list[tuple[float, float, str, float]]) -> list[int]:
    """Indices for a list of segments (lo, hi, kind, value) in value units:
    kind "add" places atoms every `value` (a value, not units) from hi down to
    lo, kind "mul" places them by the factor `value`. The top of the last
    segment is clipped to the largest admissible index. Indices are rounded
    down to multiples of the step."""
    top = spec.max_index(c, d)
    u = float(spec.unit)
    ks = {top}
    for lo, hi, kind, val in segments:
        x = min(hi / u, top)
        while x >= lo / u:
            k = int(x) // spec.step * spec.step
            if 0 < k <= top:
                ks.add(k)
            x = x - val / u if kind == "add" else x / val
    return sorted(ks)


def build(unit_log2: int, step: int, d43: int, d40: int, with_eps: bool,
          ratio: float = 1.03, low: float = 0.02, top_spacing: float | None = None,
          segments=None):
    spec = GridSpec(unit_log2, step)
    if segments is None:
        ks43 = geometric_indices(spec, 43, d43, ratio, low, top_spacing)
        ks40 = geometric_indices(spec, 40, d40, ratio, low, top_spacing)
    else:
        ks43 = segment_indices(spec, 43, d43, segments)
        ks40 = segment_indices(spec, 40, d40, segments)
    law43 = stage_law(spec, 43, d43, ks43)
    law40 = stage_law(spec, 40, d40, ks40)
    ev = FailureEvaluator(law43, law40)
    den_bits = 4 * d43 + d40
    eps_num = collapse_eps_num(WIDTHS, den_bits) if with_eps else 0
    n = max_eta(ev, den_bits, eps_num, hi=1 << (5 * unit_log2))
    eta = Fraction(n, 1 << (5 * unit_log2))
    return {"spec": spec, "law43": law43, "law40": law40, "n": n, "eta": eta,
            "d43": d43, "d40": d40,
            "den_bits": den_bits, "eps_num": eps_num, "pairs": len(ev.pair),
            "fail_num": ev.count_below(n) + eps_num}


def summarize(res) -> dict:
    eta = res["eta"]
    q0 = Fraction(HONEST_CAP + 1) / eta if eta else None
    num = res["fail_num"]
    return {
        "atoms43": len(res["law43"]), "atoms40": len(res["law40"]),
        "pair_atoms": res["pairs"],
        "kernel_pair_steps": 2 * res["pairs"] * len(res["law40"]),
        "eta_index": res["n"],
        "eta": float(eta),
        "Q0_log2": math.log2(q0) if q0 else None,
        "Q0_over_honest_energy": float(q0 / HONEST_ENERGY) if q0 else None,
        "norm_slack": math.sqrt(q0 / HONEST_ENERGY) if q0 else None,
        "certified_bits": -GROUPS * (math.log2(num) - res["den_bits"]),
    }


# ---------------------------------------------------------------------------
# Lean emission.
# ---------------------------------------------------------------------------

LEAN_HEADER = """/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.Certificates.Families.FastBool.GridCheck
"""


def lean_atoms(atoms) -> str:
    return "\n    ".join(f"({k}, {m})," for k, m in atoms)[:-1]


def emit_lean(res, path: Path, namespace: str, command: str) -> None:
    spec = res["spec"]
    b, s = spec.unit_log2, spec.step
    d43, d40 = res["d43"], res["d40"]
    law43, law40 = res["law43"], res["law40"]
    summary = summarize(res)
    den = f"2 ^ {d40} * (2 ^ {d43}) ^ 4"
    eps_line = ("1 - (1 - (1 / 2) ^ 43) ^ 4 * (1 - (1 / 2) ^ 40)" if res["eps_num"]
                else "0")
    text = f"""{LEAN_HEADER}
/-!
# FastBool comparison certificate `{namespace}`

Generated by `scripts/fastbool_certificate.py {command}`. Do not edit by hand.

The laws `stage43` and `stage40` live on multiples of `1 / 2 ^ {b}`; every positive atom index is a
multiple of `{s}`. They have {len(law43)} and {len(law40)} atoms and total masses `2 ^ {d43}` and
`2 ^ {d40}`. The product of two draws from `stage43` has {res["pairs"]} atoms after merging.
The threshold is `eta = {res["n"]} / 2 ^ {5 * b}`, about {float(res["eta"]):.3f}. With the honest
cap `C = {HONEST_CAP}` this gives a source threshold `Q0 = (C + 1) / eta`, about
`2 ^ {summary["Q0_log2"]:.3f}` or {summary["Q0_over_honest_energy"]:.0f} times the honest energy
`2 ^ 27`. The check certifies about {summary["certified_bits"]:.3f} bits.

`certificate` states the three facts that the FastBool composition needs from the comparison laws.
-/

open scoped ENNReal NNReal
open ProjectionCertificates.MultiStage

namespace ProjectionCertificates.FastBool.{namespace}

-- The checks below evaluate natural numbers with thousands of binary digits.
set_option exponentiation.threshold 100000
set_option maxRecDepth 1000000

/-- A natural number with `exp (3 * {s} / 2 ^ {b}) ≤ expStep / 2 ^ 79` (`exp_step_le`). -/
def expStep : ℕ := {spec.E}

/-- `exp (3 * {s} / 2 ^ {b})` is at most `expStep / 2 ^ 79`. -/
theorem exp_step_le : Real.exp (3 * (({s} : ℕ) : ℝ) / 2 ^ {b}) ≤ (expStep : ℝ) / 2 ^ 79 := by
  have h := Real.exp_bound' (x := (3 * {s} / 2 ^ {b} : ℝ)) (by norm_num) (by norm_num)
    (n := {EXP_TERMS}) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, expStep] at h ⊢
  exact h.trans (by norm_num)

/-- The comparison law of a 43-row stage, read with unit `1 / 2 ^ {b}`. -/
def stage43 : FiniteLaw :=
  ⟨[{lean_atoms(law43)}]⟩

/-- The comparison law of a 40-row stage, read with unit `1 / 2 ^ {b}`. -/
def stage40 : FiniteLaw :=
  ⟨[{lean_atoms(law40)}]⟩

/-- The index of the threshold: `eta = etaIndex * (1 / 2 ^ {b}) ^ 5`. -/
def etaIndex : ℕ := {res["n"]}

/-- The threshold on the energy ratio of one group. -/
def eta : ℚ≥0 := (etaIndex : ℚ≥0) *
  ((1 / 2 ^ {b}) * (((1 / 2 ^ {b}) * (1 / 2 ^ {b})) * ((1 / 2 ^ {b}) * (1 / 2 ^ {b}))))

/-- The collapse term times the denominator `{den}`. -/
def epsNum : ℕ := {res["eps_num"]}

/-- The probability bound for the event that some stage of a group collapses its input modulo `p`
(`stage_collapse_le`, one factor `1 - (1 / 2) ^ c` per stage). -/
noncomputable def collapseEps : ℝ≥0∞ := {eps_line}

/-- The masses of `stage43` add up to `2 ^ {d43}`. -/
theorem stage43_total : stage43.total = 2 ^ {d43} := by decide +kernel

/-- The masses of `stage40` add up to `2 ^ {d40}`. -/
theorem stage40_total : stage40.total = 2 ^ {d40} := by decide +kernel

/-- The small-ball check of `stage43`. -/
theorem stage43_check : smallBallCheck expStep {s} stage43 43 {d43} = true := by decide +kernel

/-- The small-ball check of `stage40`. -/
theorem stage40_check : smallBallCheck expStep {s} stage40 40 {d40} = true := by decide +kernel

/-- The atoms of `pairLaw stage43` are sorted by index. -/
theorem pair_sorted : (pairLaw stage43).atoms.IsChain (fun a b => a.1 ≤ b.1) := by decide +kernel

/-- The failure budget, as one inequality between natural numbers. -/
theorem budget :
    (failNum stage43 stage40 etaIndex + epsNum) ^ 4 * 2 ^ 136 ≤ ({den}) ^ 4 := by
  decide +kernel

/-- `collapseEps` is `epsNum` divided by the denominator. -/
theorem collapseEps_eq : collapseEps = (epsNum : ℝ≥0∞) / (({den} : ℕ) : ℝ≥0∞) := by
{collapse_proof(res)}

/-- The comparison certificate: the two stage laws lie above the small-ball bounds, and the
probability that one group's comparison quantity is below `eta`, plus the collapse term, has fourth
power at most `2 ^ (-136)`. -/
theorem certificate :
    (∀ u, smallBallBound 3 (21 / 40) 43 u ≤ cdf (stage43.toPMF (1 / 2 ^ {b})) u) ∧
    (∀ u, smallBallBound 3 (21 / 40) 40 u ≤ cdf (stage40.toPMF (1 / 2 ^ {b})) u) ∧
    (eventProbability (mulLaw (stage40.toPMF (1 / 2 ^ {b})) (iidProd (stage43.toPMF (1 / 2 ^ {b})) 4))
        (· < eta) + collapseEps) ^ 4 ≤ (2⁻¹ : ℝ≥0∞) ^ 136 := by
  refine ⟨smallBallBound_le_cdf_of_check exp_step_le stage43 43 {d43} stage43_total stage43_check,
    smallBallBound_le_cdf_of_check exp_step_le stage40 40 {d40} stage40_total stage40_check, ?_⟩
  have h43 : stage43.total ≠ 0 := by rw [stage43_total]; positivity
  have h40 : stage40.total ≠ 0 := by rw [stage40_total]; positivity
  have hD : stage40.total * stage43.total ^ 4 = {den} := by
    rw [stage40_total, stage43_total]
  rw [eta, eventProbability_mulLaw_iidProd_four stage43 stage40 _ etaIndex h43 h40
    (by positivity) pair_sorted.pairwise, hD, collapseEps_eq]
  exact budget_of_nat _ _ _ (by positivity) budget

/-! The certificate depends only on the standard axioms (no `native_decide`). -/
open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``certificate do
    unless standard.contains ax do throwError "certificate depends on the axiom {{ax}}"

end ProjectionCertificates.FastBool.{namespace}
"""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def collapse_proof(res) -> str:
    if not res["eps_num"]:
        return "  simp [collapseEps, epsNum]"
    return """  have hn : (1 : ℝ≥0) - (1 - (1 / 2) ^ 43) ^ 4 * (1 - (1 / 2) ^ 40) =
      (epsNum : ℝ≥0) / ((DEN : ℕ) : ℝ≥0) := by
    apply NNReal.coe_injective
    norm_num [NNReal.coe_sub_def, epsNum]
  have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hn
  simpa only [collapseEps, ENNReal.coe_sub, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one,
    ENNReal.coe_div (by positivity : ((DEN : ℕ) : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
    ENNReal.coe_natCast] using hc""".replace(
        "DEN", f"2 ^ {res['d40']} * (2 ^ {res['d43']}) ^ 4")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--unit-log2", type=int, default=9)
    ap.add_argument("--step", type=int, default=8)
    ap.add_argument("--ratio", type=float, default=1.03)
    ap.add_argument("--low", type=float, default=0.02)
    ap.add_argument("--top-spacing", type=float, default=None,
                    help="largest gap between atoms near the top, in units")
    ap.add_argument("--segments", default=None,
                    help='JSON list of [lo, hi, "add"|"mul", value] atom segments')
    ap.add_argument("--d43", type=int, default=56)
    ap.add_argument("--d40", type=int, default=56)
    ap.add_argument("--no-eps", action="store_true",
                    help="drop the collapse term (integer stages without wraparound)")
    ap.add_argument("--emit", type=Path, help="write a Lean certificate file")
    ap.add_argument("--namespace", default="Cert")
    ap.add_argument("--scan-widths", action="store_true",
                    help="print the smallest widths that reach 2^-136")
    ap.add_argument("--paper-constants", action="store_true",
                    help="with --scan-widths: use K = 681/1250, t = 2.5123, no collapse term")
    args = ap.parse_args()
    if args.scan_widths:
        kw = ({"k_const": Fraction(681, 1250), "tilt": Fraction(25123, 10000),
               "with_eps": False} if args.paper_constants else {"with_eps": not args.no_eps})
        for row in scan_widths(**kw):
            print(json.dumps(row))
        return
    t0 = time.time()
    segments = json.loads(args.segments) if args.segments else None
    res = build(args.unit_log2, args.step, args.d43, args.d40, not args.no_eps,
                args.ratio, args.low, args.top_spacing, segments)
    out = summarize(res)
    out["seconds"] = time.time() - t0
    print(json.dumps(out, indent=2))
    if args.emit:
        command = " ".join(sys.argv[1:])
        emit_lean(res, args.emit, args.namespace, command)


if __name__ == "__main__":
    main()
