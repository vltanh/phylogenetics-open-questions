# Palomar submission package

The standalone archive `submission.zip` contains the manuscript, proof sources,
checks and pinned Lean project. Its project path is `lean/`.

- Challenge: `PosteriorMask.Challenge`
- Solution: `PosteriorMask.Solution`
- Comparator config: `lean/palomar/PosteriorMask/comparator.json`
- Metadata: `lean/palomar/PosteriorMask/formalization.yaml`
- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: pinned by `lean/lake-manifest.json` (same reference dependency set)
- Targets: 25

The Challenge and Solution independently import only Mathlib, repeat the same
problem definitions and export exactly matching target signatures. The Solution
replays the library's proof text, checked by `lean/scripts/sync_package.py`.
The Challenge contains 25 specification holes. The corresponding Solution
proofs passed sandboxed Comparator with Lean’s default kernel. The dependency
audit permits `propext`, `Classical.choice`, and `Quot.sound`. NanoDa was
disabled in the local run. The archive is prepared for Palomar submission.

```sh
python3 lean/scripts/sync_package.py --check
python3 checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The current paper was rebuilt with Tectonic.
