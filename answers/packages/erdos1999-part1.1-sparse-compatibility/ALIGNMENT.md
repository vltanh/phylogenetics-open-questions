# Exact theorem correspondence

The finite mathematics uses the same objects on paper and in Lean: finite
categories, explicit categorical probabilities, the full finite iid word space,
and category counts. No probabilistic independence or concentration conclusion
is hidden in an input structure.

| Paper | Lean | Formal scope |
|---|---|---|
| Theorem 1, strict-frequency inequality | `frequency_certificate` | Same finite sets, equal-cardinality competing set, integer scores and strict threshold. |
| Lemma 2, cylinder event | `cylinder_mass` | Product law expanded as a finite sum of products. |
| Lemma 3, false triple collision | `cubic_mass_bound`, `repeated_mass_bound` | Same `Σ p³ ≤ y²` calculation and union over three-element coordinate subsets. |
| Theorem 4, finite-sample inequality | `finite_sample_bound` | Same `3|G|(1−x)^ℓ+C(3ℓ,3)y²`, including all `ℓ ≥ 0`. |
| Corollary 5, exponential form | `finite_sample_bound_exp` | Same replacement by `3|G|exp(−xℓ)`. |
| Theorem 6, explicit sparse inequality | `sparse_sample_bound` | Same conditions `|G|≤n`, `0≤a≤n`, `b≥0`, and `ℓa≥3n log n`, and same exact finite inequality. |
| Lemma 7, arbitrary thresholds | `count_moment`, `variable_threshold` | The good count is at most r, the bad count at least r+1. The word length is arbitrary. |
| Lemma 7, missing categories | `distinct_misses`, `missing_second_moment` | The second moment controls the probability of missing at least one designated category, including when its expected count of missing categories vanishes. |
| Theorem 8, pairwise comparison | `competitor_bound`, `optimal_competitor` | The product formula holds for disjoint categories. The optimized version assumes a strict expected gap and handles zero bad mass by a limit. |
| Theorem 8, sample size | `recovery_bound`, `cancel_shared`, `sample_size` | The events compare the actual observed scores. The union includes ties. The common base c lies strictly between zero and one. |

## Interpretation

Lean proves the finite iid bounds for actual split-set scores, including cancellation of shared categories, optimization at zero competitor mass and the logarithmic sample-size criterion. The variable threshold and second moment use the same finite product law. The CFN application substitutes the published pattern bounds into the sparse-category inequality.

The score bound is law-dependent and assumes positive expected gaps against every listed competitor. It applies to binary maximum compatibility by taking the competing internal split sets. The sparse CFN specialization gives an order n log n guarantee uniform over shapes under the specified edge probability bounds. General CFN laws can be inconsistent.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
