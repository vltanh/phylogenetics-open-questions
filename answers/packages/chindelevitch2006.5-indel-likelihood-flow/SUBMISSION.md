# Palomar source snapshot

The [standalone archive](submission/palomar-submission.tar.gz) contains the
paper, Python checks and pinned Lean project. The registered proofs
cover the local weighted lift and its sum, rational path decomposition
and integral optimality, rank-one certification and the product formulas
for maximum, total and normalized weight. The whole-history lift,
source-model correctness and logarithmic costs are manuscript arguments.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

- Lean `leanprover/lean4:v4.37.0-rc1`
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- [Palomar metadata](lean/palomar/IndelLikelihoodFlow/formalization.yaml)
- [Comparator configuration](lean/palomar/IndelLikelihoodFlow/comparator.json)
- [SHA-256](submission/SHA256SUMS)

Run `python3 checks/package_submission.py` to regenerate and byte-check the archive.
