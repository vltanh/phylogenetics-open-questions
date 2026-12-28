# Verification

## Mathematics

Avni, Cohen and Snir's Eq. (1) reduces on additive quartets to the normalization used in the paper. The product of the two quartet weights follows from the formula below Eq. (4) and the TREE-QMC implementation. See [the source comparison](SOURCES.md).

The exact checks derive the quartet tables from literal edge cuts, verify both coefficients of each affine profile identity, and verify the three leaf-deletion maps and suppressed-edge inversions by graph distances. The rigidity proofs use positive odd-cycle equations on balanced trees and an exhaustive case split on the seven-leaf caterpillar. The two attachment proofs use the stated raw normalized observations and fixed path sums.

## Lean

The Lean library and Solution build. Comparator matches the theorem statements and replays the proofs with Lean, NanoDa and verified Con-Ron. The project audit permits `propext`, `Classical.choice` and `Quot.sound`. The library also checks the algebraic specialization of the original quartet weight.

The formalization uses fixed labeled coordinate models. The manuscript and graph-derived checkers connect those coordinates to tree-edge lengths. The arbitrary-tree classification and noisy reconstruction are outside the theorem scope.
