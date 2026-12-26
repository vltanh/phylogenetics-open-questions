# Continuous likelihood in Lean

The [statement map](../docs/FORMALIZATION.md) describes the proved interface. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean, Mathlib and their dependencies.

Run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](palomar/ContinuousLikelihood/comparator.json) permits `propext`, `Classical.choice` and `Quot.sound`.
