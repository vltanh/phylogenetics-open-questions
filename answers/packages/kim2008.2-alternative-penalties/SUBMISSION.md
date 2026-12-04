# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution use the same statement interfaces. All twelve proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `AlternativePenaltiesChallenge` | Manuscript correspondence |
| --- | --- |
| `homogeneous_raw_entropy_differs` | Section 1, the raw homogeneous row entropy values differ |
| `entropy_center_identity` | Theorem 1, row-centroid KL decomposition on finite support |
| `centered_entropy_zero` | Theorem 1, nonnegative centered entropy and its zero set |
| `olsen_profile` | Theorem 2, closed-form profile and exact excess |
| `olsen_zero_iff_proportional` | Theorem 2, proportional profile zero set even for zero site totals |
| `hard_marginal_disagreement` | Proposition 5, opposite hard and marginal score inequalities |
| `marginal_entropy_gap` | Equation (3), exact marginal variational entropy gap at a single pattern |
| `enough_moments` | Theorem 6, full finite-grid moments identify the rate masses |
| `too_few_moments` | Theorem 6, too few finite-grid moments leave every interior target ambiguous |
| `marginal_mixture_optimizer` | Theorem 6, unique marginal moment fit and distance bound |
| `conditional_gradient_certificate` | Proposition 7, conditional-gradient score certificate |
| `quantized_rate_law_bound` | Proposition 8, rate binning TV bound given the kernel Lipschitz bound |

The real-valued entropy decomposition covers the case in which the center includes the support of the mean. The extended-real case is in the paper. The finite rate-mixture optimizer takes the coercivity bound as a hypothesis, which the manuscript proves from the full moment system. The rate-bin comparison similarly takes the kernel TV bound as a hypothesis. The compactness arguments, continuous rate moment ambiguity, and line search are proved or described in the paper.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/AlternativePenalties/comparator.json) · [Palomar metadata](lean/palomar/AlternativePenalties/formalization.yaml)
