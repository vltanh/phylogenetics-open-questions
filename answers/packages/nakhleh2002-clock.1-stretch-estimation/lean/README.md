# Molecular-clock stretch in Lean

See the [statement map](../docs/FORMALIZATION.md) for the verified scope. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean, Mathlib and their dependencies.

Run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](palomar/ClockStretch/comparator.json) selects the proved interface and permits `propext`, `Classical.choice` and `Quot.sound`.
