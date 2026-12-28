# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/TomCompletion/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/TomCompletion/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/TomCompletion/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Pair coverage (`lem:cover`) | [Order](../lean/TomCompletion/Order.lean) | `inf_upper_covers`, `inf_four_choices`, `pair_coverage` |
| Depth and separation (`lem:depth`) | [Order](../lean/TomCompletion/Order.lean) | `rankGap_mono`, `rankGap_strictMono` |
| Depth and separation (`lem:depth`) | [Origins](../lean/TomCompletion/Origins.lean) | `originDistance_eq`, `depth_bot`, `positive_witness`, `depth_rankGap` |
| Kernel completion (`lem:min`) | [Metric](../lean/TomCompletion/Metric.lean) | `min_close`, `minSix_close`, `minSix_eq`, `common_exact`, `common_close`, `completedDistance_close`, `ancestralSlack_close`, `overlap_exact`, `overlap_close` |
| Classification from a kernel (`thm:kernel`) | [Recovery](../lean/TomCompletion/Recovery.lean) | `inf_lt_of_not_le`, `ancestorCandidate_correct`, `sameCandidate_correct`, `arcCandidate_correct`, `kernel_reconstruction`, `data_reconstruction` |
| Classification from a kernel (`thm:kernel`) | [Main](../lean/TomCompletion/Main.lean) | `tom_reconstruction`, `observed_labels` |
| Shared contrasts (`lem:contrast`) | [Triple](../lean/TomCompletion/Triple.lean) | `shared_error`, `label_test`, `pair_tests` |
| Reconstruction below the quarter gap (`thm:radius`) | [Triple](../lean/TomCompletion/Triple.lean) | `tom_sharp_reconstruction` |
| Uniqueness of a labelled realization (`lem:iso`) | [Quotient](../lean/TomCompletion/Quotient.lean) | `order_realizations` |
| Origin formulas (`lem:formula`) | [Origins](../lean/TomCompletion/Origins.lean) | `one_parent_ancestors`, `two_parent_ancestors`, `sum_indicator`, `one_parent_origin`, `two_parent_origin` |
| Errors with arbitrary representatives (`lem:arbitrary`) | [Main](../lean/TomCompletion/Main.lean) | `representative_height_error`, `tom_one_parent_weight_error`, `tom_two_parent_weight_error`, `recovered_positive` |
| Errors with arbitrary representatives (`lem:arbitrary`) | [Origins](../lean/TomCompletion/Origins.lean) | `clipped_error`, `one_parent_weight_error`, `two_parent_weight_error` |
| Height scans (`lem:scans`) | [Main](../lean/TomCompletion/Main.lean) | `estimated_height_strictMono`, `maximal_height_parent`, `second_parent_selection` |
| A short list of ancestors (`lem:short`) | [Parents](../lean/TomCompletion/Parents.lean) | `parent_label`, `parent_on_list`, `list_maximum`, `list_second` |
| Intersection of the parent witnesses (`lem:witness`) | [Parents](../lean/TomCompletion/Parents.lean) | `witness_meet`, `witness_intersection` |
| Intersection of the parent witnesses (`lem:witness`) | [Estimates](../lean/TomCompletion/Estimates.lean) | `hybrid_error` |
| Weight and support recovery (`thm:error`) | [Estimates](../lean/TomCompletion/Estimates.lean) | `regular_estimate`, `hybrid_estimate`, `weight_positive`, `support_test` |
| Scaled finite examples (`lem:scale`) | [Endpoint](../lean/TomCompletion/Endpoint.lean) | `scale_distance`, `scale_depth`, `scale_fit` |
| Topology obstruction (`thm:lower`) | [Endpoint](../lean/TomCompletion/Endpoint.lean) | `endpoint_models`, `topology_obstruction` |
| Weight and support obstructions (`thm:weights`) | [Endpoint](../lean/TomCompletion/Endpoint.lean) | `weight_models`, `weight_values`, `two_point_error`, `weight_obstruction` |
| Upper bound by unordered pairs (`lem:count`) | [Size](../lean/TomCompletion/Size.lean) | `vertex_bound` |
| Interval order (`lem:segments`) | [Size](../lean/TomCompletion/Size.lean) | `segment_eq`, `extremes_bijective`, `endpoint_injective`, `hull_size`, `segment_breadth`, `hull_breadth` |
| Interval covers and origins (`lem:hull`) | [Size](../lean/TomCompletion/Size.lean) | `segment_order`, `segment_cover`, `hull_base`, `hull_root_parent`, `hull_parent`, `hull_tom` |
| Sharp size and failure of the linear estimate (`thm:sharp`) | [Size](../lean/TomCompletion/Size.lean) | `sharp_size`, `linear_bound_counterexample` |
| Signature refinement (`lem:codes`) | [Quotient](../lean/TomCompletion/Quotient.lean) | `signature_step`, `signature_complete` |

## Definitions and scope


[Defs](../lean/TomCompletion/Defs.lean) defines the source order, originating weights, distance and completion rules. [TripleDefs](../lean/TomCompletion/TripleDefs.lean) defines the shared overlap test and the parent list. [WitnessDefs](../lean/TomCompletion/WitnessDefs.lean) gives the finite tables for the lower bounds. [IntervalDefs](../lean/TomCompletion/IntervalDefs.lean) defines the interval family.

The statement `tom_sharp_reconstruction` returns surjectivity and exact membership, equality, comparison and cover tests. A diagonal pair represents its label by `observed_labels`. The comparison table determines a unique isomorphism between realizations by `order_realizations`.

The graph in the weight obstruction uses `Reticulate.t` for the vertex labelled $t_0$ in the paper. The endpoint proofs use kernel reduction for finite tests. Positive real scaling extends the integer examples to arbitrary error radii.

Lean works in the finite ancestry order with arcs defined by covers. The correspondence with the graphical presentation, running time and Python implementation are outside the kernel proofs. The finite examples in the proof use explicit meet and weight tables.
