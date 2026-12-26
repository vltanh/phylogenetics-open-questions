# Palomar preparation

This package verifies the selected-winner test in the stationary, ascertained
binary quartet model. The project root is
`answers/packages/cavender1981.4-filtered-parsimony-calibration/lean` on `main`.
In the archive, the path is `cavender1981.4-filtered-parsimony-calibration/lean`.

Submission components are in `lean/palomar/CavenderCalibration/`:

- `Challenge.lean`: imports Mathlib only; copies the complete definitions and
  gives 16 independent theorem obligations.
- `Solution.lean`: imports the proof library and restates those theorem signatures
  exactly.
- `comparator.json`: checks all 16 targets; permits only `propext`, `Quot.sound`,
  and `Classical.choice`; enables NanoDa.
- `formalization.yaml`: v0.4 registry metadata, written in JSON-compatible YAML.

Run `lake build` from the project root. The archive includes the pin, paper,
Challenge, Solution, metadata, finite checks, and license.
