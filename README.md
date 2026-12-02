# Projection certificates

Lean proofs of soundness and completeness for structured multi-stage random projections. Each stage multiplies the previous output by a fresh random ternary matrix and reduces modulo a prime. The library currently proves the projection guarantees used in *Aerie: Efficient Aggregation of Falcon Signatures*. It is also the shared home for the projection lemmas that FastBool will use.

## Build

Install [elan](https://github.com/leanprover/elan), then run:

```sh
git clone https://github.com/quangvdao/projection-certificates.git
cd projection-certificates
lake exe cache get
lake build
```

The toolchain and Mathlib revision are pinned. The default build checks the Aerie proofs, their transitive axiom dependencies, and the specification constants. It succeeds only if these checks pass. The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Main theorems

In [`ProjectionCertificates/Aerie/Falcon.lean`](ProjectionCertificates/Aerie/Falcon.lean), namespace `ProjectionCertificates.Aerie`:

- `falcon512_projection_sound` and `falcon1024_projection_sound`: false acceptance probability at most 2⁻¹³⁶.
- `falcon512_projection_complete` and `falcon1024_projection_complete`: honest rejection probability at most 2⁻¹²⁹ + 2⁻¹⁴².

These results cover the supported padded batch geometries up to 65,536 records. Soundness assumes bounded public coefficients, centered signature coefficients `s2` bounded by 2047, and the rowwise norm identities modulo the proof field. The source is fixed before the independent projection randomness is sampled. The conclusions concern the integer norm and ring equations; the rest of Aerie's proof system is outside this development.

### FastBool

The FastBool model uses ideal i.i.d. ternary cores in four independent chains. The AES-CTR sampler is outside the model. The theorems cover both primes and source lengths `n = 2^k` for `20 ≤ k ≤ 34`. The source is fixed before sampling. [FastBool.Main](ProjectionCertificates/FastBool/Main.lean)

- `fastbool_p64_sound` and `fastbool_p128_sound` give a false acceptance probability of at most `2^-136` when the centered squared source norm is at least `Q0 k` and every stage meets its fan-in bound.
- `fastbool_p64_complete` and `fastbool_p128_complete` give an honest rejection probability of at most `2^-40` when the centered squared source norm is at most `n`, as for binary sources.
- `fastbool_p64_lift` and `fastbool_p128_lift` give the integer lift inequalities. `fastbool_p64_lift_real` and `fastbool_p128_lift_real` give the real form, `Q0 k + √(n * Q0 k) < p`.

The default build audits these eight theorems and the field-model correspondence `chainField_map_valMinAbs`. The certificate note lists the source thresholds for both primes. [FastBool certificate](scripts/fastbool-certificate.md)

## Provenance

This repository started as the Aerie import closure of CertifiedProjections at revision `7f02baa9036cab0dffb2b6728d622d90ec701c5d`, together with its two validation modules. It was previously named `aerie-projections`. It is now developed separately from CertifiedProjections, and its modules live under `ProjectionCertificates.*` rather than `CertifiedProjections.*`, so a project can depend on both. It builds without CertifiedProjections. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
