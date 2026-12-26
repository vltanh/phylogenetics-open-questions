# Statement and proof correspondence

Lean proves path validity, scores and optimizer bounds for all window sizes, simultaneous extrema, the refinement and mixture results, signed identities, exchangeability and tail bounds, the conflict certificate and the family omission inequalities. The paper supplies the history models and the interpretation of the software and study. Python evaluates the archived summary tables.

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
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsValid` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsFeasible` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsFrequency` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsAnchored` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsScore` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsOptimal` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsPairCount` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsMetrics` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsMaximizer` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `allWindowsLength` |
| Proposition 1 | [WindowGeneral](../lean/DecodingAttribution/WindowGeneral.lean) | `windowExtrema` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omissionFloor_le` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omissionFloor_attained` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omission_residual` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omission_spread` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omission_sharp` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omission_combine` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omission_zero_iff` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `robust_conflict` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omission_tradeoff` |
| Theorem 4 | [Robust](../lean/DecodingAttribution/Robust.lean) | `omission_dichotomy` |

## Meaning of the hypotheses

Rows and residue positions start at zero. `Valid` asks for nonempty columns, at most one residue of each row per column and exact row traces. `pairs` orients each link by increasing row index. `Feasible` imposes observed transitions between emitted counts. `weightedScore` multiplies column width by the number of sample entries containing that column. Since a valid alignment cannot use a residue twice, this is the empirical objective up to a common factor.

`toyPaths` lists the compatible paths, `toyScoreGap` gives the scores and `toyUnique` identifies the maximizer. `singleton_optimum` uses a feasible path reaching the width bound. `allWindowsFeasible` constructs the path for arbitrary $n$ and `allWindowsFrequency` counts the columns on admissible paths. `windowExtrema` identifies a supported draw that simultaneously maximizes recall and minimizes expansion for every optimizer. The Lean index starts at zero. The middle draw has index $\lfloor n/2\rfloor-1$. `windowMaximizer` checks the actual path construction for $n=25$ including the integer rounding of the recall bound. `star_limits` concerns the stated bounds when the entire support is available.

`refinement_iff` gives the criterion used for each level of the nested partition description. The paper derives the integer counts by summing pair masses. `attribution_simplex` uses real masses on latent worlds. The recall and expansion identities use rational arithmetic. `gap_exchange` uses a symmetric finite weight matrix. The paper applies it separately to each draw and averages. `gap_tail` takes the resulting centering and bounds as hypotheses and requires independence across families.

`pair_order` uses the columns witnessing the links to prove coordinate monotonicity. `conflict_bound` treats each occurrence separately and assumes the rank separation checked by [the certificate code](../checks/conflicts.py). It applies to each repeated row pair under the common evolutionary relation assumption. The Lean statements do not encode the external files or infer molecular identity.


`robust_conflict` sums the rank bounds of repeated pairs whose families avoid an omitted set. `omission_combine` minimizes over the division of a budget between disjoint components. `omission_sharp` concerns arbitrary allocations within a group's family set. `omission_tradeoff` and `omission_dichotomy` constrain the spread of the categories. The [family checker](../checks/family.py) uses subset enumeration and a separate branching recurrence on the archived conflict summaries.
