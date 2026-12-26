# Statement and proof correspondence

Lean proves the finite decoder examples, the general singleton criterion, the frequency and severity bounds and their limits, the refinement criterion, mixture witnesses, signed identities, exchangeability and tail bounds, and the rank certificate. The paper supplies the history models, the general path construction, the application to the study and the interpretation of software and data. Python checks the empirical inputs and arithmetic.

| Paper | Library | Declaration |
|---|---|---|
| Theorem 1 and Section 2 | [Toy](../lean/DecodingAttribution/Toy.lean) | `toyPaths` |
| Theorem 1 and Section 2 | [Toy](../lean/DecodingAttribution/Toy.lean) | `toyPosterior` |
| Theorem 1 and Section 2 | [Toy](../lean/DecodingAttribution/Toy.lean) | `toyScoreGap` |
| Theorem 1 and Section 2 | [Toy](../lean/DecodingAttribution/Toy.lean) | `toyUnique` |
| Theorem 1 and Section 2 | [Toy](../lean/DecodingAttribution/Toy.lean) | `toyMaximizer` |
| Theorem 1 and Section 2 | [Toy](../lean/DecodingAttribution/Toy.lean) | `toyDrawMetrics` |
| Theorem 1 and Section 2 | [Toy](../lean/DecodingAttribution/Toy.lean) | `toyDegenerate` |
| Proposition 1 | [Partition](../lean/DecodingAttribution/Partition.lean) | `total_width` |
| Proposition 1 | [Partition](../lean/DecodingAttribution/Partition.lean) | `starts_anchor` |
| Proposition 1 | [Optimal](../lean/DecodingAttribution/Optimal.lean) | `singleton_optimum` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowFrequency` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowScore` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowAnchored` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowValid` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowFeasible` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowMetrics` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowDecodeStats` |
| Proposition 1 | [Window](../lean/DecodingAttribution/Window.lean) | `windowEffect` |
| Proposition 1 | [WindowOptimal](../lean/DecodingAttribution/WindowOptimal.lean) | `windowMaximizer` |
| Proposition 1 | [Severity](../lean/DecodingAttribution/Severity.lean) | `star_singleton_count` |
| Proposition 1 | [Severity](../lean/DecodingAttribution/Severity.lean) | `star_interval_count` |
| Proposition 1 | [Severity](../lean/DecodingAttribution/Severity.lean) | `star_severity` |
| Proposition 1 | [Severity](../lean/DecodingAttribution/Severity.lean) | `star_limits` |
| Theorem 2 and Section 3 | [Overlap](../lean/DecodingAttribution/Overlap.lean) | `refinement_valid` |
| Theorem 2 and Section 3 | [Overlap](../lean/DecodingAttribution/Overlap.lean) | `common_alignment` |
| Theorem 2 and Section 3 | [Overlap](../lean/DecodingAttribution/Overlap.lean) | `refinement_iff` |
| Theorem 2 and Section 3 | [Overlap](../lean/DecodingAttribution/Overlap.lean) | `attributionCorners` |
| Theorem 2 and Section 3 | [Bounds](../lean/DecodingAttribution/Bounds.lean) | `attribution_total` |
| Theorem 2 and Section 3 | [Bounds](../lean/DecodingAttribution/Bounds.lean) | `attribution_simplex` |
| Section 5.1 | [Bounds](../lean/DecodingAttribution/Bounds.lean) | `paired_omissions` |
| Section 4 | [Draws](../lean/DecodingAttribution/Draws.lean) | `recall_mean_frequency` |
| Section 4 | [Draws](../lean/DecodingAttribution/Draws.lean) | `same_draw_decomposition` |
| Section 4 | [Draws](../lean/DecodingAttribution/Draws.lean) | `signed_recall` |
| Proposition 2 | [Calibration](../lean/DecodingAttribution/Calibration.lean) | `gap_swap` |
| Proposition 2 | [Calibration](../lean/DecodingAttribution/Calibration.lean) | `gap_bounds` |
| Proposition 2 | [Calibration](../lean/DecodingAttribution/Calibration.lean) | `gap_exchange` |
| Proposition 2 | [Calibration](../lean/DecodingAttribution/Calibration.lean) | `gap_tail` |
| Proposition 2 | [Calibration](../lean/DecodingAttribution/Calibration.lean) | `benchmark_bound` |
| Theorem 3 | [Chain](../lean/DecodingAttribution/Chain.lean) | `pair_order` |
| Theorem 3 | [Conflict](../lean/DecodingAttribution/Conflict.lean) | `conflict_bound` |

## Meaning of the hypotheses

Rows and residue positions start at zero. `Valid` asks for nonempty columns, at most one residue of each row per column and exact row traces. `pairs` orients each link by increasing row index. `Feasible` imposes observed transitions between emitted counts. `weightedScore` multiplies column width by the number of sample entries containing that column. Since a valid alignment cannot use a residue twice, this is the empirical objective up to a common factor.

`toyPaths` lists the compatible paths, `toyScoreGap` gives the scores and `toyUnique` identifies the maximizer. `singleton_optimum` uses a feasible path reaching the width bound. The paper constructs this path for arbitrary $n$ and identifies the intervals counted by `star_singleton_count` and `star_interval_count`. `windowMaximizer` checks the actual path construction for $n=25$ including the integer rounding of the recall bound. `star_limits` concerns the stated bounds when the entire support is available.

`refinement_iff` gives the criterion used for each level of the nested partition description. The paper derives the integer counts by summing pair masses. `attribution_simplex` uses real masses on latent worlds. The recall and expansion identities use rational arithmetic. `gap_exchange` uses a symmetric finite weight matrix. The paper applies it separately to each draw and averages. `gap_tail` takes the resulting centering and bounds as hypotheses and requires independence across families.

`pair_order` uses the columns witnessing the links to prove coordinate monotonicity. `conflict_bound` treats each occurrence separately and assumes the rank separation checked by [the certificate code](../checks/conflicts.py). It applies to each repeated row pair under the common evolutionary relation assumption. The Lean statements do not encode the external files or infer molecular identity.
