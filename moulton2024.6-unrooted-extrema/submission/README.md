# Palomar submission draft

Question: `moulton2024.6`; catalogue result status: **Partial**. The four all-size sharp comparison results are claimed.

The archive `source.tar.gz` contains the complete question directory and its source checksum manifest. Archive path: `moulton2024.6-unrooted-extrema/lean`.

Independent modules `Unrooted.Challenge` and `Unrooted.Solution` contain **31 matched targets** and **19 copied definitions/types**, including both inductive tree types. The canonical library and independent Solution have no intentional proof holes or custom axioms. Challenge placeholders are deliberate.

Lean and Mathlib are pinned to `v4.37.0-rc1`; metadata follows the included v0.4 schema. Comparator permits only `propext`, `Quot.sound` and `Classical.choice`, and requests NanoDa. `lean/scripts/Audit.lean` enforces the same axiom boundary after compilation.

**Not executed:** Lean compilation/elaboration, kernel checking, axiom audit, Comparator, NanoDa, external Palomar submission or acceptance. This is a source-reviewed submission draft prepared for downstream validation.
