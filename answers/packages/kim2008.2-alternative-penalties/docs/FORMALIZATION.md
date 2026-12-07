# Formalization scope

| Declaration in `AlternativePenalties` | Manuscript claim |
| --- | --- |
| `homogeneous_raw_entropy_differs` | Section 1, deterministic and uniform rows give different homogeneous entropy penalties |
| `entropy_center_identity` | Theorem 1, row-centroid KL decomposition on finite support |
| `centered_entropy_zero` | Theorem 1, nonnegative centered entropy and its zero set |
| `olsen_profile` | Theorem 2, weighted projection and exact excess |
| `olsen_zero_iff_proportional` | Theorem 2, proportional profile zero set including zero site totals |
| `hard_marginal_disagreement` | Proposition 5, opposite hard and marginal score inequalities for specified patterns |
| `marginal_entropy_gap` | Section 4, marginal variational entropy gap at one pattern |
| `enough_moments` | Theorem 6, distinct finite-grid nodes and sufficient moments identify the weights |
| `too_few_moments` | Theorem 6, insufficient moments leave every interior finite-grid target ambiguous |
| `marginal_mixture_optimizer` | Theorem 6, existence, uniqueness and target bound with the stated moment coercivity |
| `conditional_gradient_certificate` | Proposition 7, finite-grid objective-gap bound |
| `quantized_rate_law_bound` | Proposition 8, bounded-bin rate comparison under the kernel TV Lipschitz hypothesis |

The [manuscript](paper.pdf) covers the extended-real entropy case, parameter-space penalty limits, continuous moment ambiguity, and the asymptotic discrepancy for deterministic assignments. It also derives the coercivity hypothesis from full finite-grid moments, the conditional-gradient convergence rate, and the tree-specific Jukes–Cantor coupling bound. The Lean optimizer assumes fixed positive likelihoods and a given coercivity constant. The rate-binning theorem applies the Lipschitz bound to a measurable coupled quantization under a probability measure.
