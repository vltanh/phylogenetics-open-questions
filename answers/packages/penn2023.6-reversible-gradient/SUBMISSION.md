# Prepared Palomar package — Claimed result

The archive `submission.zip` contains this complete question directory, including the
paper, exact checks and receipts, proof modules, independent Palomar Challenge/Solution,
comparator configuration, v0.4 metadata, and Lean/Mathlib pins. `SHA256SUMS` records every
payload file. The archive is reproducible with `python scripts/package.py` and uses fixed
ZIP timestamps.

## Entry points

- Lean project: `lean/`
- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, input tag `v4.37.0-rc1`
- Independent challenge: `lean/palomar/ReversibleGradME/Challenge.lean`
- Standalone full proof: `lean/palomar/ReversibleGradME/Solution.lean`
- Comparator: `lean/palomar/ReversibleGradME/comparator.json`
- Metadata: `lean/palomar/ReversibleGradME/formalization.yaml`
- Axiom inspection: `lean/scripts/Audit.lean`

Challenge and Solution use the same `ReversibleGradMEChallenge` namespace, canonical
definitions, and public theorem signatures. They must be elaborated independently; neither
imports the other. The library ordering follows the requested Fischer reference layout.
Local Comparator accepted all 30 targets. The only dependencies in the executable axiom
reports are `propext`, `Quot.sound`, and `Classical.choice`.

## Reproduce the Lean checks

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Local verification used a cache matching the dependency lock. Local Comparator replayed
all 30 targets with the default Lean kernel, using a temporary copy of `comparator.json`
with NanoDa disabled because it was unavailable. The included configuration enables NanoDa.

The **Claimed** result is the specialized reversible evaluator and its quadratic storage
bound. Cubic gradient evaluation by reverse AD is credited to the original implementation.
