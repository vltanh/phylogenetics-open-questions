# Palomar preparation

**Status: Partial.** The exact size is proved for the stated stationary, ascertained binary quartet model. The inaccessible original full text and the unproved strictly finite-edge supremum prevent a claim that the historical question is fully settled.

The project path is `cavender1981.4-filtered-parsimony-calibration/lean`.

Submission components are in `lean/palomar/CavenderCalibration/`:

- `Challenge.lean`: imports Mathlib only; copies the complete definitions and
  gives 16 independent theorem obligations.
- `Solution.lean`: imports the proof library and restates those theorem signatures
  exactly.
- `comparator.json`: checks all 16 targets; permits only `propext`, `Quot.sound`,
  and `Classical.choice`; enables NanoDa.
- `formalization.yaml`: v0.4 registry metadata, written in JSON-compatible YAML.

The source package is prepared for submission validation. It has **not** been
compiled or submitted. Do not describe it as accepted, kernel-verified, or fully
historically resolving the source question.

Future validation commands, from `lean/`:

```sh
lake exe cache get
lake build
python3 scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CavenderCalibration/comparator.json
```

The final `submission.zip` contains this question directory, including the license,
manuscript, pinned project, metadata and checks. Extract it and use the project
path stated above. No external submission has been performed.
