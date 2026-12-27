# Palomar submission package

**Partial answer to `gavryushkin2016.2`.** The local verification covers the theorem targets below. External submission is separate.

Use `answers/packages/gavryushkin2016.2-prior-continuity/lean` from the repository or `lean` from the extracted package. The bundle `palomar-submission.zip` contains the paper, project and independent checks.

- Challenge: `PriorContinuity.Challenge`
- Solution: `PriorContinuity.Solution`
- Namespace: `PriorContinuityChallenge`
- Comparator: `lean/palomar/PriorContinuity/comparator.json`
- Metadata: `lean/palomar/PriorContinuity/formalization.yaml`, official schema v0.4.
- Lean/Mathlib: `v4.37.0-rc1`, with lockfile.
- [The statement map](checks/statement-map.json) relates the numbered results to the targets.

The Challenge imports Mathlib and uses placeholders for the target statements. The standalone Solution imports Mathlib and contains the definitions and proofs. The script `checks/verify.py` checks the signatures and verifies that the Solution reproduces the library under the Challenge namespace.

## Source and numerical checks

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/build_archive.py --check
```

## Local Lean checks

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PriorContinuity/comparator.json
```

The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
