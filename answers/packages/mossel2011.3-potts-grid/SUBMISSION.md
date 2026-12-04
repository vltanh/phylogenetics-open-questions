# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution share the same statement interfaces. All eight proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `PottsGridChallenge` | Manuscript correspondence |
| --- | --- |
| `potts_composition` | Section 1, composition of Potts edge fidelities |
| `common_degradation` | Lemma 2, common stochastic degradation of heterogeneous leaf laws |
| `observable_calibration` | Lemma 3, maximal posterior and the effective symmetric call channel |
| `calibrated_pair_agreement` | Lemma 3, equation (1), agreement of disjoint-clade call distributions |
| `calibration_ratio_error` | Lemma 4, uniform ratio error for the corrected path fidelity |
| `exact_grid_censor` | Lemma 4, exact short-distance mask and nearest-grid recovery |
| `sibling_quartet_filter` | Lemma 5, sibling filter given its quartet witness conditions |
| `logarithmic_complete_grid_recovery` | Theorem 1, logarithmic-sample recovery of the exact leaf distance matrix |

The main statistical guarantee returns the entire exact leaf grid-distance matrix, which determines the suppressed weighted tree. The draft states the sibling filter given the quartet witness conditions proved in the manuscript. The pseudocode, running-time and rational arithmetic bounds, and the geometric length reconstruction are in the manuscript and reference implementation. The complete-tree structure is represented by finite words and a leaf-label permutation.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/PottsGrid/comparator.json) · [Palomar metadata](lean/palomar/PottsGrid/formalization.yaml)
