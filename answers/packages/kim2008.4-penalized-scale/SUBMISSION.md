# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution share the same statement interfaces. Lean proves the cutoff product inequality, the conditional box gap given a supporting inequality and the finite residual estimate given per-step ascent. The remaining targets contain proof placeholders.

| Declaration in `PenalizedScaleChallenge` | Manuscript correspondence |
| --- | --- |
| `jc_variance_identity` | Section 1, the variance coefficient in Equation (1) |
| `cutoff_joint_product` | Proposition 1, likelihood kernel smoothing at one full assignment |
| `equal_patterns_tied` | Proposition 2, exact tying of equal patterns at positive penalty |
| `fixed_center_minorizer` | Theorem 3, the fixed-center penalty minorizer and equality |
| `mean_fixed_point_optimal` | Theorem 3 and Theorem 5, joint first-order optimality at the weighted center |
| `central_likelihood_affine` | Section 4, an affine likelihood on the central edge |
| `affine_scalar_response` | Section 4, equation (3), scalar observed-likelihood response |
| `box_support_gap` | Theorem 5, a supporting upper gap on the conditional maximum |
| `gem_residual_bound` | Proposition 4, summing the projected residual for a fixed topology |

The cutoff declaration records the product inequality on any complete assignment. The manuscript applies it to the marginal likelihood and penalty. Mean and conditional-gap declarations take explicit supporting inequalities, and the residual theorem takes the objective ascent estimate. Two-pass pruning, exact site likelihood evolution, and the assembly and timing of the algorithm remain in the manuscript and implementation.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/PenalizedScale/comparator.json) · [Palomar metadata](lean/palomar/PenalizedScale/formalization.yaml)
