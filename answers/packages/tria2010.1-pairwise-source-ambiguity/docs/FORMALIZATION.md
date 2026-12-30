# Proof map

The labels in the [paper](paper.pdf) and [its source](paper.tex) follow
the order below. Each target belongs to `PairwiseAmbiguityChallenge`.
The [declaration map](theorem-map.tsv) records fully qualified names.
The audit follows dependencies through supporting declarations until it
reaches numbered results. References inside each paper proof agree with
these dependencies, grouped by label.

## Interpretation

- Leaves 1 through 4 correspond to indices 0 through 3. Pair indices
  0 through 5 represent 12, 13, 14, 23, 24 and 34. `ab_cd`,
  `ac_bd` and `ad_bc` represent the splits A, B and C.
- `slack` is the minimum in the image criterion. `rootScale` is
  the rational scale at which the cross-product equation vanishes.
  `exchange` interchanges leaves 3 and 4. `correction` takes the
  negative logarithm.
- `cfn` sums the hidden binary states, `expansion` is its sign
  expansion, `fourth` is the pendant product and `parity` is the
  observed sign product. `omits` means invariance under changing one
  coordinate. `allPlus` is a single pattern indicator.
- `histogram` gives letter multiplicities, `fiberMass` the probability
  of that histogram and `featureCount` the vector of totals it determines.
  `Grid` indexes the matched histograms. `risk` adds the two error
  probabilities, and `testingError` specializes to Hamming counts.

The arbitrary-tree interpretation of the graft, executable checks and
[Gaussian calculation](Gaussian.md) are outside the formal statements.

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `lem:channel` | `channel_row` | [Channels](../lean/PairwiseAmbiguity/Channels.lean) | The equal-input channel has unit row sums. |
| `lem:channel` | `channel_compose` | [Channels](../lean/PairwiseAmbiguity/Channels.lean) | Successive channels multiply fidelities. |
| `lem:channel` | `pair_mixture` | [Channels](../lean/PairwiseAmbiguity/Channels.lean) | Pair laws are affine in fidelity. |
| `lem:channel` | `mismatch` | [Channels](../lean/PairwiseAmbiguity/Channels.lean) | The mismatch probability scales the fidelity deficit. |
| `lem:channel` | `fidelity_range` | [Geometry](../lean/PairwiseAmbiguity/Geometry.lean) | Positive edge fidelities give pair entries strictly between zero and one. |
| `prop:gap` | `sharp_raw_gap` | [Geometry](../lean/PairwiseAmbiguity/Geometry.lean) | Compute the sharp raw wrong-split advantage. |
| `lem:image` | `slack_pos` | [Geometry](../lean/PairwiseAmbiguity/Geometry.lean) | Positive slack expresses all strict coordinate inequalities. |
| `lem:image` | `quartet_pair_image` | [Geometry](../lean/PairwiseAmbiguity/Geometry.lean) | Characterize the positive quartet image by slack and a cross identity. |
| `lem:image` | `parameter_squares` | [Geometry](../lean/PairwiseAmbiguity/Geometry.lean) | Invert the pair map to recover the edge squares. |
| `lem:residual` | `slack_bounds` | [Residual](../lean/PairwiseAmbiguity/Residual.lean) | The minimum controls each coordinate and polynomial slack. |
| `lem:residual` | `small_weight` | [Scale](../lean/PairwiseAmbiguity/Scale.lean) | The permitted weight is below both internal fidelity and one. |
| `lem:residual` | `residual_positive` | [Residual](../lean/PairwiseAmbiguity/Residual.lean) | Subtracting a small component preserves strict positivity slacks. |
| `lem:scale` | `scale_formula` | [Scale](../lean/PairwiseAmbiguity/Scale.lean) | The rational scale solves the prescribed center with nonzero denominator. |
| `lem:scale` | `competitor_positive` | [Scale](../lean/PairwiseAmbiguity/Scale.lean) | The alternative has positive edge parameters. |
| `lem:scale` | `solve_residue` | [Scale](../lean/PairwiseAmbiguity/Scale.lean) | The affine determinant equation gives the exact residual pair match. |
| `lem:scale` | `center_positive` | [Mimic](../lean/PairwiseAmbiguity/Mimic.lean) | The denominator, scale and residual satisfy the needed strict conditions. |
| `thm:match` | `fourth_gap` | [Mimic](../lean/PairwiseAmbiguity/Mimic.lean) | Bound the quartet fourth coefficient from below. |
| `thm:match` | `quantitative_match` | [Mimic](../lean/PairwiseAmbiguity/Mimic.lean) | Match all pairs while multiplying the fourth coefficient by more than one plus half the weight. |
| `thm:match` | `prescribed_alternative` | [Mimic](../lean/PairwiseAmbiguity/Mimic.lean) | A prescribed alternative gives a strictly larger fourth coefficient. |
| `thm:overlap` | `open_alternative` | [Overlap](../lean/PairwiseAmbiguity/Overlap.lean) | The rational construction persists throughout a neighborhood. |
| `thm:overlap` | `fixed_overlap` | [Overlap](../lean/PairwiseAmbiguity/Overlap.lean) | Both alternative topologies work with the same sufficiently small weight. |
| `thm:overlap` | `overlapping_alternatives` | [Overlap](../lean/PairwiseAmbiguity/Overlap.lean) | The common image contains a ball about the original pair vector. |
| `thm:nonadditive` | `metric_neighborhood` | [Nonadditive](../lean/PairwiseAmbiguity/Nonadditive.lean) | Corrected distances near the quartet obey strict triangle inequalities. |
| `thm:nonadditive` | `nonadditive_ambiguity` | [Nonadditive](../lean/PairwiseAmbiguity/Nonadditive.lean) | Every neighborhood contains a ball of genuinely nonadditive common observations. |
| `prop:graft` | `graft_equality` | [Geometry](../lean/PairwiseAmbiguity/Geometry.lean) | Mixture equality propagates through arbitrary fixed attachments. |
| `lem:binary` | `cfn_law` | [Channels](../lean/PairwiseAmbiguity/Channels.lean) | The binary quartet formula by hidden states is normalized with full support. |
| `lem:binary` | `binary_formula` | [Parity](../lean/PairwiseAmbiguity/Parity.lean) | Expand the binary law in pair signs and the fourth coefficient. |
| `lem:marginal` | `parity_cancels` | [Parity](../lean/PairwiseAmbiguity/Parity.lean) | An observable omitting one leaf is orthogonal to parity. |
| `lem:marginal` | `lower_marginals` | [Parity](../lean/PairwiseAmbiguity/Parity.lean) | The joint law on any proper subset depends only on pairs. |
| `lem:marginal` | `pair_means` | [Parity](../lean/PairwiseAmbiguity/Parity.lean) | The pair mismatch means agree. |
| `lem:marginal` | `parity_gap` | [Parity](../lean/PairwiseAmbiguity/Parity.lean) | The parity expectation difference is the coefficient difference. |
| `lem:marginal` | `parity_mean` | [Parity](../lean/PairwiseAmbiguity/Parity.lean) | The parity expectation equals the fourth coefficient. |
| `lem:mass` | `histogram_mass` | [Histogram](../lean/PairwiseAmbiguity/Histogram.lean) | Compute the product mass of a histogram. |
| `lem:mass` | `read_histogram` | [Histogram](../lean/PairwiseAmbiguity/Histogram.lean) | Feature totals factor through the histogram. |
| `lem:central` | `central_mass` | [Mass](../lean/PairwiseAmbiguity/Mass.lean) | A central histogram has a uniform Stirling lower bound. |
| `lem:round` | `bounded_rounding` | [Round](../lean/PairwiseAmbiguity/Round.lean) | Round a real null vector to the integer kernel with bounded error. |
| `lem:round` | `balanced_shift` | [Round](../lean/PairwiseAmbiguity/Round.lean) | Under equal means the rounded shift preserves both size and every feature. |
| `lem:grid` | `grid_size` | [Grid](../lean/PairwiseAmbiguity/Grid.lean) | The size of the perturbation grid compensates for individual histogram mass. |
| `lem:grid` | `matched_histograms` | [Grid](../lean/PairwiseAmbiguity/Grid.lean) | Construct injective central grids with matching feature totals. |
| `thm:barrier` | `common_mean_barrier` | [Risk](../lean/PairwiseAmbiguity/Risk.lean) | Equal feature means force uniformly positive risk for every sample size. |
| `cor:aggregate` | `aggregate_lower` | [Risk](../lean/PairwiseAmbiguity/Risk.lean) | The Hamming count matrix has a uniform testing obstruction. |
| `cor:aggregate` | `aggregate_error_bounded_away_from_zero` | [Risk](../lean/PairwiseAmbiguity/Risk.lean) | The obstruction holds in particular for all sufficiently long samples. |
| `thm:separate` | `unequal_mean_test` | [Separation](../lean/PairwiseAmbiguity/Separation.lean) | A differing feature mean admits a deterministic test with exponentially small risk. |
| `thm:contrast` | `binary_contrast` | [Contrast](../lean/PairwiseAmbiguity/Contrast.lean) | The same full-support quartet models resist Hamming tests but separate by one pattern count. |
