# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/MedianBarrier/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/MedianBarrier/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/MedianBarrier/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Edit distance on arbitrary words (`lem:word`) | [Words](../lean/MedianBarrier/Words.lean) | `word_attained`, `word_lower`, `word_reversal`, `word_zero`, `word_self`, `word_splice`, `words_metric` |
| One-letter observations (`lem:column`) | [Alignment](../lean/MedianBarrier/Alignment.lean) | `delete_columns_words`, `delete_columns_cost`, `cost_right_empty`, `edit_delete_all`, `edit_le_alignment`, `edit_attained`, `edit_to_is_column_minimum`, `edit_length_bound`, `nonsingleton_edit_lower`, `edit_singleton` |
| First scoring metric (`lem:metric`) | [Metric](../lean/MedianBarrier/Metric.lean) | `distance_self`, `distance_symmetric`, `distance_upper`, `distance_positive`, `distance_triangle`, `scoring_is_metric`, `scoring_range`, `distance_to_leaf_hub`, `distance_to_leaf_leaf`, `distance_to_leaf_decoy`, `decoy_leaf_lower` |
| Candidates in the first metric (`lem:candidates`) | [Candidates](../lean/MedianBarrier/Candidates.lean) | `word_singleton`, `subset_hub_cost`, `subset_decoy_supported`, `sum_zero_at`, `subset_leaf_cost`, `subset_nonsingleton_lower`, `every_subset_median_is_singleton`, `extend_to_block`, `hub_is_no_small_subset_median`, `leaf_is_candidate`, `decoy_is_median`, `decoy_is_candidate`, `candidate_characterization` |
| Costs in the first metric (`thm:original`) | [Optima](../lean/MedianBarrier/Optima.lean) | `sum_membership`, `star_hub_cost`, `star_leaf_cost`, `star_decoy_cost`, `leaf_cost_int`, `decoy_cost_int`, `strict_point_gaps`, `hub_is_unique_global_optimum`, `candidate_cost_lower`, `candidate_cost_attained`, `exact_pool_optimum` |
| Triple obstruction and rational witnesses (`thm:triple`) | [Ratio](../lean/MedianBarrier/Ratio.lean) | `triple_pool_value`, `witness_parameters`, `witness_cost_gap`, `no_factor_below_two` |
| Triple obstruction and rational witnesses (`thm:triple`) | [Main](../lean/MedianBarrier/Main.lean) | `triple_star_obstruction` |
| Averaging over leaves (`lem:leaf`) | [UpperBound](../lean/MedianBarrier/UpperBound.lean) | `double_incidence`, `star_medoid_upper` |
| Finite upper bound (`thm:upper`) | [FiniteBound](../lean/MedianBarrier/FiniteBound.lean) | `light_subset`, `subset_triangle`, `subset_bound`, `representative_bound`, `pair_at_equality`, `all_ties_strict` |
| Sharp scoring metric (`lem:sharp`) | [SharpMetric](../lean/MedianBarrier/SharpMetric.lean) | `sharp_self`, `sharp_symmetric`, `sharp_upper`, `sharp_positive`, `sharp_triangle`, `sharp_is_metric`, `sharp_range` |
| Closure under median generation (`thm:closed`) | [Stability](../lean/MedianBarrier/Stability.lean) | `sharp_singleton`, `support_dominates`, `sharp_pool_forward`, `sharp_pair_lower`, `sharp_pool_exact`, `common_competitor`, `median_stability`, `iterated_pool_exact` |
| Exact sharp instances (`thm:witness`) | [Sharpness](../lean/MedianBarrier/Sharpness.lean) | `sharp_hub`, `sharp_leaf`, `sharp_decoy`, `sharp_pool_value`, `sharp_optimum`, `finite_witness` |
| Supremum for edit-distance stars (`thm:edit`) | [Transfer](../lean/MedianBarrier/Transfer.lean) | `word_median_exists`, `strict_word_bound`, `sharp_score`, `sharp_word`, `sharp_objective`, `sharp_seed`, `hull_exact`, `sharp_word_witness` |

## Definitions and scope

[Defs](../lean/MedianBarrier/Defs.lean) gives ordinary gap columns, the recurrence against a one-letter target and the alphabet with a letter per subset. The scoring table `distance` has parameter `M`, and `IsCandidate` includes every median tie. [SharpDefs](../lean/MedianBarrier/SharpDefs.lean) defines the cross-multiplication coefficient `finiteBound n p`, the metric median predicates, the second scoring table `sharp` and the closure on one-letter inputs. [WordDefs](../lean/MedianBarrier/WordDefs.lean) defines the minimum alignment score `wordMetric` and the unrestricted median closure `MedianHull`.

In `representative_bound` the allowed labels include the leaves and at least one median of every subset of size `p`. For `2 ≤ p < n` and positive reference cost, `all_ties_strict` gives a strict inequality when all tied subset medians are available. `words_metric` and `word_median_exists` supply the hypotheses on arbitrary finite strings over a metric scoring table. `strict_word_bound` is the corresponding statement on alignments.

The theorem `hub_is_unique_global_optimum` concerns the first metric when `n ≥ 2p+2`. For the second metric, `iterated_pool_exact` proves the closure on labels of length one. `hull_exact` connects it to unrestricted generation, since each earlier median must have length one. `sharp_optimum` gives the unique global minimizer and `sharp_pool_value` gives the minimum over the closure. `sharp_word_witness` supplies a star within `1/(qn)` of the finite upper bound for any positive integer `q`.

The alphabet and the integer scoring table vary by instance. The finite inequalities and witnesses are cross-multiplied in Lean. Supremum and limiting arguments, table size and the Python implementation are outside Lean. The conclusion concerns exact medians and the specified candidate restriction.
