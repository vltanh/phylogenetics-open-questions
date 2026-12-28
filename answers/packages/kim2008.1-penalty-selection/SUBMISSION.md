# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution use the same statement interfaces. All twelve proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `PenaltySelectionChallenge` | Manuscript correspondence |
| --- | --- |
| `centroid_identity` | Theorem 1, least-squares centroid identity |
| `separated_profile` | Theorem 1, separated training profile |
| `same_pattern_fit` | Theorem 1, equal fits for sites with the same probability function |
| `jc_transition_rounding` | Theorem 2, pointwise stability of JC transitions under upward rounding |
| `variance_after_rounding` | Theorem 2, variance change under upward rounding |
| `grid_comparison` | Theorem 2, comparison with rounded site vectors and a grid mean |
| `predictive_probability` | Equation (3), positive normalized empirical mixture predictor |
| `empirical_pair_coverage` | Theorem 3, simultaneous holdout coverage |
| `retention_regret` | Theorem 3, retention and predictive regret |
| `quartet_character_formula` | Proposition 4, quartet Fourier coordinate |
| `quartet_separation` | Proposition 4, total variation and KL separation |
| `exclude_wrong_topology` | Corollary 5, exclusion of a wrong topology after coverage |

The finite real profile excludes unobserved objectives with zero probability at an observed site, where the manuscript sets the log likelihood to minus infinity. The grid bound is represented by an edge inequality, a variance bound, and a joint-objective comparison given the corresponding site log bound. The KL statement treats positive competing probabilities as in the smoothed predictors. The closed-boundary representation and topology screening algorithm are in the manuscript.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/PenaltySelection/comparator.json) · [Palomar metadata](lean/palomar/PenaltySelection/formalization.yaml)
