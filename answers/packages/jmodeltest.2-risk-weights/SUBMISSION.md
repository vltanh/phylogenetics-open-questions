# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution use the same statement interfaces. All fourteen proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `RiskWeightsChallenge` | Manuscript correspondence |
| --- | --- |
| `three_score_obstruction` | Proposition 1, a three-model risk collision |
| `two_score_inverse` | Proposition 1, recovery from two exact raw scores |
| `strict_negative_type` | Theorem 2, strict negative type of unsquared Euclidean distance |
| `quotient_mass_fiber` | Theorem 2, exact class-mass equivalence |
| `sharp_summary_range` | Corollary 3, sharp ranges for a linear model summary |
| `conditional_average_extrema` | Following Corollary 3, the conditional-average extrema are attained at class allocations |
| `inverse_stability` | Proposition 4, stability for the unit-sum linear inverse |
| `stability_at_most_pair_distance` | Proposition 4, close fits bound the coercivity constant |
| `optimum_exists_unique` | Theorem 5, existence and uniqueness for all regret budgets |
| `optimum_interior_gibbs` | Theorem 5, unique positive Gibbs multiplier |
| `optimum_boundary` | Theorem 5, zero and full regret budgets and constant gaps |
| `optimum_scale` | Corollary 6, affine risk invariance expressed on the centered gaps |
| `optimum_refinement` | Corollary 6, duplication with preserved reference mass |
| `branch_average_regret` | Corollary 6, branch-vector averaging guarantee |

The statements use finite vectors for models and real-valued risks. Affine invariance is expressed as positive scaling of excess risks, which already cancel a common additive offset. The rounded-score simplex projection, optional-prefix algorithm and numerical implementation stay in the paper.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/RiskWeights/comparator.json) · [Palomar metadata](lean/palomar/RiskWeights/formalization.yaml)
