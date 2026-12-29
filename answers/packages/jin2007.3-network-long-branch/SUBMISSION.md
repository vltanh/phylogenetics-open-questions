# Palomar source snapshot

The [standalone archive](submission/palomar-submission.tar.gz) contains the
draft paper, exact checks and a pinned Lean project. The registered proofs
cover the explicit displayed splits, arbitrary finite-alphabet quartet
cost, fixed-backbone comparison, finite-state correlation identities
and score bounds, and the deterministic block count identity.

The general population block-gap proposition is stated as `NetworkLongBranch.linkedExpectationStatement`. Its proof, the copy/redraw probability bounds, the open parameter
region and the large-sample conclusions are in the manuscript.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

- Lean `leanprover/lean4:v4.37.0-rc1`
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- [Palomar metadata](lean/palomar/NetworkLongBranch/formalization.yaml)
- [Comparator configuration](lean/palomar/NetworkLongBranch/comparator.json)
- [SHA-256](submission/SHA256SUMS)

Run `python3 checks/package_submission.py` to regenerate and byte-check
the source archive.
