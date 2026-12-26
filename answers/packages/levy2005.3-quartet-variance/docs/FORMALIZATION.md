# Draft Lean correspondence

The table carrier uses all ordered indices for convenience, and squared norms and quartet contrasts sum over the unordered pairs and four-sets exactly once. A first-step input has two special membership bits and a row of outside membership bits for each size-$m$ subset. The covariance definition gives the independent raw-error product factors. The zero-mean Gaussian probability uses the three independent standard-normal coordinates from the last part of Theorem 4.

| Manuscript claim | Draft Lean target |
| --- | --- |
| Lemma 1, quartet loss and pendant projection | `quartet_loss_identity` |
| Theorem 2, optimal first-step weight and exact loss difference | `first_weight_optimal` |
| Theorem 3, covariance after a common-weight join | `covariance_reduction` |
| Theorem 3, low-work moment formula | `product_projection` |
| Theorem 4, strict monotonicity of correct-split probability given the Gaussian representation | `gaussian_split_probability` |
| Section 5, split and pendant decomposition of a shared edge | `shared_edge_decomposition` |

Six proof bodies remain unfinished. The graph-level induction, the Gaussian law after reducing the symmetric five-taxon model, the operation count and the clean-input topology bridge are written in the manuscript and/or checked in Python, with no corresponding Lean declarations in this draft. Lean compilation and Comparator were deferred.
