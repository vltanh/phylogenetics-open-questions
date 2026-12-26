# Statement and proof correspondence

Lean checks the copy-count moment identity and strict node increments for a nonempty taxon set, ratio convergence, linkage and error inequalities, half-edge formulas, exact filtered matrices and BME comparisons, the homogeneous perturbation estimates, and the multicopy coefficients, tail and strict quartet inequalities. The manuscript supplies the branching and coupling arguments, path and search geometry, interpretation of the masks, and correspondence to the mathematical algorithms.

| Paper | Library | Declaration |
|---|---|---|
| Theorem 1 | [Moments](lean/DiscoCount/Moments.lean) | `observed_first` |
| Theorem 1 | [Moments](lean/DiscoCount/Moments.lean) | `observed_cross` |
| Theorem 1 | [Moments](lean/DiscoCount/Moments.lean) | `survival_positive` |
| Theorem 1 | [Moments](lean/DiscoCount/Moments.lean) | `copy_count_similarity` |
| Theorem 1 | [Moments](lean/DiscoCount/Moments.lean) | `second_moment_step` |
| Theorem 1 | [Moments](lean/DiscoCount/Moments.lean) | `positive_internal_increment` |
| Source and scope | [Limits](lean/DiscoCount/Limits.lean) | `iid_ratio_limit` |
| Theorem 1 | [Limits](lean/DiscoCount/Limits.lean) | `count_limit` |
| Theorem 1 | [Limits](lean/DiscoCount/Limits.lean) | `height_distance` |
| Theorem 1 | [Limits](lean/DiscoCount/Limits.lean) | `mean_comparison` |
| Theorem 1 | [Limits](lean/DiscoCount/Limits.lean) | `sibling_separation` |
| Theorem 1 | [Limits](lean/DiscoCount/Limits.lean) | `count_error` |
| Theorem 2 | [Wings](lean/DiscoCount/Wings.lean) | `path_wing` |
| Theorem 2 | [Wings](lean/DiscoCount/Wings.lean) | `positive_pendant` |
| Theorem 2 | [Wings](lean/DiscoCount/Wings.lean) | `positive_unfiltered_internal_length` |
| Exchangeable filtering | [Wings](lean/DiscoCount/Wings.lean) | `exchangeable_length` |
| Theorem 5 | [Wings](lean/DiscoCount/Wings.lean) | `twin_reattachment` |
| Theorem 5 | [Wings](lean/DiscoCount/Wings.lean) | `stable_optimum` |
| Theorem 3 | [Filtered](lean/DiscoCount/Filtered.lean) | `filtered_quartet_violation` |
| Theorem 4 | [Filtered](lean/DiscoCount/Filtered.lean) | `filtered_bme_improving_nni` |
| Theorem 5 | [Blocks](lean/DiscoCount/Blocks.lean) | `block_quartet_violation` |
| Theorem 5 | [Blocks](lean/DiscoCount/Blocks.lean) | `block_bme_improving_nni` |
| Theorem 6 | [Rare](lean/DiscoCount/Rare.lean) | `rare_den_pos` |
| Theorem 6 | [Rare](lean/DiscoCount/Rare.lean) | `rare_coefficients` |
| Theorem 6 | [Expansion](lean/DiscoCount/Expansion.lean) | `rare_ranges` |
| Theorem 6 | [Expansion](lean/DiscoCount/Expansion.lean) | `rare_tail` |
| Theorem 6 | [Expansion](lean/DiscoCount/Expansion.lean) | `rare_ratio` |
| Theorem 6 | [Expansion](lean/DiscoCount/Expansion.lean) | `rare_sign` |
| Theorem 6 | [Expansion](lean/DiscoCount/Expansion.lean) | `rare_failure` |
| Theorem 6 | [Expansion](lean/DiscoCount/Expansion.lean) | `rare_estimator` |
| Theorem 5 | [Robustness](lean/DiscoCount/Robustness.lean) | `clock_error` |
| Theorem 5 | [Robustness](lean/DiscoCount/Robustness.lean) | `clock_ratio` |
| Theorem 6 | [Robustness](lean/DiscoCount/Robustness.lean) | `mask_error` |
| Theorem 6 | [Robustness](lean/DiscoCount/Robustness.lean) | `expansion_error` |

## Copy counts

The conditional laws in `Defs` follow in the manuscript from the tree Markov transitions, aligned tip multipliers and conditionally independent reporting. The expectation proofs use integrability and square-integrability of the scaled processes. The paper derives these by taking conditional means of the scaled tips. Positive observation probability and the strict internal increment require at least one leaf. The ratio law uses pairwise independence across families, with no independence needed between numerator and denominator. The hierarchy argument interprets increasing internal levels and applies separation to all pairs between current clades.

## Internode distances

The pure-loss calculation conditions on survival along the relevant path. `Wings` checks the half-edge algebra and positivity. The exchangeable case uses the probability of meeting both disjoint wings. The path and endpoint interpretations, including terminal multicopy subtrees, are in the manuscript.

`Filtered` and `Blocks` evaluate restrictions by summing over masks. The latter also evaluates the three-cherry competitor. The clock proof uses the geometry of reattaching a missing twin and the BME weight sum to transfer the scalar inequalities. `Robustness` bounds the contamination budget and its effect on each ratio. The independent graph enumeration checks the unique optimum and the gap on all subsets where a choice of topology is possible.

`Rare` evaluates the leading coefficients using the two stem histories. In `Expansion` the tail has a geometric majorant. `rare_estimator` assumes the resulting per-pair numerator and denominator errors are at most `400 f²`. The paper verifies these hypotheses using the mask probability estimate in `Robustness` and the bound on the size of each genealogy. The geometric distribution, restriction masks, stochastic couplings and NJ and BME choice rules are mathematical inputs.

## Source conventions

The [DISCO study](https://doi.org/10.1093/sysbio/syab070) specifies the filter and research question. [SpeciesRax](https://doi.org/10.1093/molbev/msab365) gives the minimum in equation (3). The [USTAR paper](https://doi.org/10.1109/TCBB.2016.2604812) treats full coverage in equation (10). The [species mapping](https://github.com/pranjalv123/ASTRID/blob/8aca5004e7a3fbb63f90a4ed25baea45a00a273c/src/multind.cpp) and [accumulation code](https://github.com/pranjalv123/ASTRID/blob/8aca5004e7a3fbb63f90a4ed25baea45a00a273c/src/astrid.cpp) implement averaging within trees before aggregation with coverage masks. The [pair parser](https://github.com/pranjalv123/phylokit/blob/1aba1a93495077267e1db1d138938d9f80678c98/phylokit/DistanceMatrix.cpp) motivates the alternative length for a parenthesized two-leaf tree. The [FastME interface](https://github.com/pranjalv123/ASTRID/blob/8aca5004e7a3fbb63f90a4ed25baea45a00a273c/src/DistanceMethods/FastMEInterface.cpp) uses balanced taxon addition and passes the requested improvement choices to the search. The theorems concern the mathematical distance and topology rules. They do not verify a specific binary or its numerical tolerances.
