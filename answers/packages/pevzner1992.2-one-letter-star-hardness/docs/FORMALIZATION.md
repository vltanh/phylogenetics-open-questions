# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/StarGuide/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/StarGuide/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/StarGuide/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Communication and incidence (`lem:guide`) | [Approximation](../lean/StarGuide/Approximation.lean) | `weight_outside` |
| Communication and incidence (`lem:guide`) | [Counting](../lean/StarGuide/Counting.lean) | `sum_offdiag_const`, `total_offdiag_const`, `endpoint_incidence`, `guide_distinct`, `leaf_distinct`, `hub_indicator_total`, `hub_leaf_count`, `fixed_hub_some`, `fixed_hub_optionCongr`, `parameter_bounds` |
| Communication and incidence (`lem:guide`) | [Binary](../lean/StarGuide/Binary.lean) | `positive_weight` |
| Score comparison (`lem:score`) | [Alignment](../lean/StarGuide/Alignment.lean) | `guideScore_mono` |
| Score comparison (`lem:score`) | [Reduction](../lean/StarGuide/Reduction.lean) | `within_nonneg`, `within_mono`, `bad_count_bounds`, `bad_term_le`, `zero_bad_iff_clique_partition` |
| Score comparison (`lem:score`) | [Binary](../lean/StarGuide/Binary.lean) | `strict_spoke` |
| Score comparison (`lem:score`) | [Metric](../lean/StarGuide/Metric.lean) | `missing_nonneg`, `missing_le_one` |
| Uniform padding and counts (`lem:pad`) | [Padding](../lean/StarGuide/Padding.lean) | `mem_selected`, `mem_fiber`, `count_eq`, `count_and`, `mark_eq`, `mark_false`, `pad_iff`, `pad_uniform` |
| Uniform padding and counts (`lem:pad`) | [ExactCover](../lean/StarGuide/ExactCover.lean) | `regular_size` |
| Incidence board (`lem:incidence`) | [Padding](../lean/StarGuide/Padding.lean) | `prefix_count`, `extended_left`, `extended_right`, `extended_private`, `represent_exists`, `left_count`, `right_count`, `extended_balanced`, `extended_cover_iff` |
| Block representation (`lem:decompose`) | [Factor](../lean/StarGuide/Factor.lean) | `partition_factor`, `owner_count`, `factor_touch`, `star_block` |
| Residual edge (`lem:residual`) | [Factor](../lean/StarGuide/Factor.lean) | `left_reservation`, `residual_iff`, `right_of_factor` |
| Line graph factor (`thm:factor`) | [Factor](../lean/StarGuide/Factor.lean) | `row_count`, `row_unique`, `line_factor_iff`, `many_misses`, `line_sparse` |
| Size and an unused incidence (`lem:size`) | [ExactCover](../lean/StarGuide/ExactCover.lean) | `total_edges`, `bit_width`, `many_blocks`, `instance_exists` |
| Size and an unused incidence (`lem:size`) | [Weight](../lean/StarGuide/Weight.lean) | `root_exists` |
| Column counts (`lem:bits`) | [Bits](../lean/StarGuide/Bits.lean) | `occupied_size`, `hits_size`, `hits_occupied`, `bit_one`, `bit_gap`, `unit_eq_sum`, `diff_lower`, `gap_lower`, `hit_lower`, `before_count`, `shift_count`, `equal_columns` |
| Spacing (`lem:spacing`) | [Bits](../lean/StarGuide/Bits.lean) | `small_shift`, `hit_inter`, `ham_formula`, `aligned_lower`, `ungapped_eq`, `packed_eq` |
| Spacing (`lem:spacing`) | [Weight](../lean/StarGuide/Weight.lean) | `ham_symm` |
| Spacing (`lem:spacing`) | [Binary](../lean/StarGuide/Binary.lean) | `bit_lower`, `unshifted_score` |
| Spacing (`lem:spacing`) | [Boundary](../lean/StarGuide/Boundary.lean) | `ordinary_min` |
| An all-zero row (`lem:zero`) | [Bits](../lean/StarGuide/Bits.lean) | `zero_stem` |
| An all-zero row (`lem:zero`) | [Boundary](../lean/StarGuide/Boundary.lean) | `ordinary_rigidity` |
| An all-zero row (`lem:zero`) | [Binary](../lean/StarGuide/Binary.lean) | `best_zero_ungapped` |
| Weight at most one (`thm:light`) | [Boundary](../lean/StarGuide/Boundary.lean) | `light_apart`, `light_distance`, `light_identity`, `light_optimal` |
| Endpoint words (`lem:words`) | [Encoding](../lean/StarGuide/Encoding.lean) | `place_inj`, `cross_ne`, `weight_two`, `encode_even`, `encode_apart`, `pair_inter`, `encode_common`, `ham_encode`, `encode_distinct`, `coordinate_bound` |
| Hub comparison (`lem:hub`) | [Binary](../lean/StarGuide/Binary.lean) | `binary_within`, `binary_spokes`, `binary_hub`, `count_misses`, `binary_gap`, `binary_center` |
| Zero-center threshold (`thm:binary`) | [Binary](../lean/StarGuide/Binary.lean) | `normalize_binary`, `binary_threshold`, `best_binary_iff`, `binary_exists`, `binary_factor` |
| Zero-center threshold (`thm:binary`) | [ExactCover](../lean/StarGuide/ExactCover.lean) | `exact_binary` |
| Anchor distances (`lem:anchored`) | [Weight](../lean/StarGuide/Weight.lean) | `anchored_weight`, `anchored_apart`, `anchored_coordinate`, `root_distance`, `leaf_distance`, `root_bounds`, `anchored_bounds`, `anchored_distinct` |
| Unique median (`lem:spokes`) | [Weight](../lean/StarGuide/Weight.lean) | `root_spokes`, `other_spokes`, `root_score` |
| Center exchange (`lem:swap`) | [Weight](../lean/StarGuide/Weight.lean) | `swap_center`, `swap_leaf`, `swap_within`, `swap_improves`, `root_normalize`, `best_root` |
| Constant-weight threshold (`thm:hard`) | [Weight](../lean/StarGuide/Weight.lean) | `root_threshold`, `exact_anchored`, `optimal_guide_iff` |
| Metric spread (`lem:metric`) | [Metric](../lean/StarGuide/Metric.lean) | `missing_symm`, `letter_self`, `letter_symm`, `letter_bounds`, `letter_le_twice`, `symbol_self`, `symbol_symm`, `symbol_bounds`, `scoring_is_metric`, `near_uniform`, `letter_hub`, `letter_real`, `hub_indicator_nonneg`, `letter_with_hub_correction` |
| One-column alignment (`lem:column`) | [Alignment](../lean/StarGuide/Alignment.lean) | `words_have_length_one`, `pairScore_is_column_sum`, `pairScore_lower`, `canonical_is_minimum`, `one_column_attains` |
| One-letter center gap (`lem:gap`) | [Reduction](../lean/StarGuide/Reduction.lean) | `hub_score_identity`, `nonhub_spoke_lower`, `nonhub_within_lower`, `nonhub_score_gap`, `every_hub_beats_nonhub`, `normalize_guide` |
| One-letter threshold (`thm:single`) | [Main](../lean/StarGuide/Main.lean) | `exact_threshold`, `factor_threshold`, `optimal_center`, `optimal_hub_iff`, `optimizer_exists` |
| Gluing along a center (`lem:glue`) | [Panels](../lean/StarGuide/Panels.lean) | `raw_cons`, `cost_cons`, `agrees_cons`, `agrees_gap`, `piece_left`, `piece_right`, `glue_pair`, `agrees_trans`, `glue_family` |
| Median guarantee (`thm:approx`) | [Panels](../lean/StarGuide/Panels.lean) | `panel_properties` |
| Median guarantee (`thm:approx`) | [Approximation](../lean/StarGuide/Approximation.lean) | `within_bound`, `guide_sandwich`, `spoke_total`, `guide_ratio`, `median_bound` |

## Definitions and scope

[Defs](../lean/StarGuide/Defs.lean) specifies the guide permutations, one-letter alignments, metrics and scores. [Structures](../lean/StarGuide/Structures.lean) defines incidence predicates, edge boards, binary placements and the general column-list model.

The row type `Node t r` is `Option (Fin t × Fin r)`. The label `none` is the distinguished row, and `p none` is the center chosen by the permutation. The gap in a one-letter cell is a further option layer. In binary placements a gap is a column outside the occupied set. Empty columns have zero cost. The score `guideScore` doubles each spoke weight and sums internal costs in both orders.

For regular triples, `pad` constructs the layers, `extend` supplies private neighbors, and `represents` requires exactly the incidences in a simple board. The hypotheses of `exact_anchored` are attained by `instance_exists` and `root_exists`. The indexing equivalence can be any enumeration. A word is the finite set of locations of its ones. The zero-center family is `encode`, the constant-weight family `anchored`. The thresholds at integer offset `z` are `binaryBase t r + 2*z` and `rootBase t r + 2*z`. The supplied-metric threshold is `baseline D t r + z`.

The list model in `glue_family` uses a group index for each noncenter row and agrees on the center word, every retained word and the pair costs internal to each group including its spokes. The median bound is expressed by cross multiplication and includes the case of zero optimum.

Guide costs are doubled. The binary proof uses strictly increasing letter placements and any indexing of the stated incidences and coordinates. The median bound assumes attainable pairwise minima and lower bounds, with integer costs. Shortest-path interpretation, external NP-completeness results, algorithmic complexity including the approximation schemes, and the Python implementation are outside Lean.
