# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/CommonOutgroup/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/CommonOutgroup/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/CommonOutgroup/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Triplet witnesses (`lem:basic`) | [Base](../lean/CommonOutgroup/Base.lean) | `displays_symm`, `displays_ne_right` |
| Triplet witnesses (`lem:basic`) | [Cut](../lean/CommonOutgroup/Cut.lean) | `mem_shown`, `laminar_overlap` |
| Triplet witnesses (`lem:basic`) | [Charge](../lean/CommonOutgroup/Charge.lean) | `proper_shown`, `minimal_cluster`, `different_split` |
| Triplet witnesses (`lem:basic`) | [Ratio](../lean/CommonOutgroup/Ratio.lean) | `swap_shown` |
| Oriented counts (`lem:count`) | [Parity](../lean/CommonOutgroup/Parity.lean) | `option_lt_or_gt`, `option_lt_asymm`, `card_eq_twice_half`, `oriented_score_twice_sorted`, `score_eq_sorted`, `oriented_input_twice_sorted`, `input_size_eq_sorted` |
| Oriented counts (`lem:count`) | [Common](../lean/CommonOutgroup/Common.lean) | `mem_listed`, `listed_iff`, `listed_card`, `shown_twice`, `listed_twice`, `listed_extra` |
| Oriented counts (`lem:count`) | [Cut](../lean/CommonOutgroup/Cut.lean) | `shown_card` |
| Oriented counts (`lem:count`) | [Base](../lean/CommonOutgroup/Base.lean) | `distinctPairs_card` |
| Connected pairs (`lem:path`) | [Calls](../lean/CommonOutgroup/Calls.lean) | `mem_piece`, `path_symm`, `member_center`, `child_subset`, `call_subset`, `comparable_calls`, `mem_relatives`, `path_cluster`, `proper_class`, `proper_piece` |
| The component recursion (`thm:run`) | [Calls](../lean/CommonOutgroup/Calls.lean) | `mem_run`, `run_tree`, `run_aho` |
| The component recursion (`thm:run`) | [Charge](../lean/CommonOutgroup/Charge.lean) | `aho_fits`, `run_fits` |
| Additional triplets (`thm:extra`) | [Charge](../lean/CommonOutgroup/Charge.lean) | `loss_witness` |
| Additional triplets (`thm:extra`) | [Ratio](../lean/CommonOutgroup/Ratio.lean) | `loss_gain`, `compare_sets`, `aho_bound`, `run_bound` |
| Restricted partitions (`lem:classes`) | [Classes](../lean/CommonOutgroup/Classes.lean) | `in_class`, `class_subset`, `class_symm`, `class_nested`, `class_equal`, `class_refinement`, `mem_assigned`, `mem_node`, `node_sound`, `cover_shown`, `node_disjoint`, `node_card` |
| Restricted partitions (`lem:classes`) | [Total](../lean/CommonOutgroup/Total.lean) | `sum_classes` |
| Cost of a split (`lem:weights`) | [Weights](../lean/CommonOutgroup/Weights.lean) | `push_weight`, `split_identity`, `balanced_product`, `half_product_bound`, `product_gain`, `split_bound` |
| Total triplets (`thm:total`) | [Total](../lean/CommonOutgroup/Total.lean) | `largest_class`, `local_comparison`, `node_comparison`, `total_bound`, `run_total` |
| A common outgroup (`thm:common`) | [Base](../lean/CommonOutgroup/Base.lean) | `ingroup_mem`, `ingroup_card`, `canonical_tree`, `canonical_display`, `canonical_fits`, `canonical_oriented_score`, `canonical_score` |
| A common outgroup (`thm:common`) | [LowerBound](../lean/CommonOutgroup/LowerBound.lean) | `fallback_display`, `encodePair_displayed`, `encodePair_injective`, `common_outgroup_oriented_lower_bound`, `common_outgroup_lower_bound`, `common_outgroup_optimum`, `common_outgroup_extra_optimum` |
| Component stars (`lem:component`) | [Common](../lean/CommonOutgroup/Common.lean) | `link_edge`, `root_path`, `lifted_path`, `root_piece`, `big_child`, `common_run` |
| Two cliques (`lem:split`) | [Split](../lean/CommonOutgroup/Split.lean) | `mem_batch`, `batch_card`, `batch_disjoint`, `two_clade_score`, `two_clade_input`, `disjoint_images`, `two_clade_count`, `split_covered`, `split_reach`, `split_component`, `split_run`, `split_consensus`, `split_score` |
| Simultaneous equality (`thm:sharp`) | [Sharp](../lean/CommonOutgroup/Sharp.lean) | `exact_counts`, `sharp_simultaneous` |
| Cliques and stars (`lem:blocks`) | [Blocks](../lean/CommonOutgroup/Blocks.lean) | `none_not_side`, `some_mem_side`, `separated_none_first`, `separated_none_second`, `side_card`, `side_disjoint`, `separated_tree`, `separated_display`, `separated_some_none`, `separated_some_some`, `separated_oriented_score`, `separated_score`, `two_block_optimum_score` |
| Cliques and stars (`lem:blocks`) | [Build](../lean/CommonOutgroup/Build.lean) | `sparse_sub_dense`, `sparse_covered`, `dense_covered`, `dense_fits_separated`, `sparse_fits_separated`, `Reach.mono`, `dense_reach_side`, `sparse_reach_iff`, `dense_reach_iff`, `component_eq_side`, `build_eq_separated`, `dense_build`, `sparse_build`, `dense_build_score`, `sparse_build_score` |
| Cliques and stars (`lem:blocks`) | [Counts](../lean/CommonOutgroup/Counts.lean) | `dense_input_size`, `nonzero_fin_card`, `sparse_input_size` |
| Sparse inputs and consensus (`thm:stars`) | [Counts](../lean/CommonOutgroup/Counts.lean) | `dense_extra_scores`, `dense_extra_ratio`, `total_ratio_identity`, `dense_extra_unbounded` |
| Sparse inputs and consensus (`thm:stars`) | [Consensus](../lean/CommonOutgroup/Consensus.lean) | `dense_consensus_input`, `dense_consensus_feasible`, `two_tree_consensus_optimum` |
| Sparse inputs and consensus (`thm:stars`) | [Main](../lean/CommonOutgroup/Main.lean) | `sparse_total_unbounded` |
| Sparse inputs and consensus (`thm:stars`) | [Common](../lean/CommonOutgroup/Common.lean) | `sharp_build` |
| Computing the closure (`thm:probes`) | [Reduction](../lean/CommonOutgroup/Reduction.lean) | `forced_iff` |
| Computing the closure (`thm:probes`) | [Closure](../lean/CommonOutgroup/Closure.lean) | `group_complement`, `resolve_other`, `probe_size`, `probe_sound`, `probe_contains`, `mem_shared`, `mem_forced`, `probe_intersection` |
| Crossing labels (`lem:delete`) | [Cut](../lean/CommonOutgroup/Cut.lean) | `mem_colors` |
| Crossing labels (`lem:delete`) | [Deletion](../lean/CommonOutgroup/Deletion.lean) | `deletion_iff`, `budget_iff`, `mem_mandatory`, `mandatory_test`, `residual_colors`, `residual_avoidable`, `residual_cost`, `residual_transfer` |
| Size of the reduction (`lem:input`) | [Cut](../lean/CommonOutgroup/Cut.lean) | `node_inj`, `marker_ne_node`, `node_ne_anchor`, `demands_proper` |
| Size of the reduction (`lem:input`) | [Size](../lean/CommonOutgroup/Size.lean) | `demands_sparse`, `demands_cover` |
| Size of the reduction (`lem:input`) | [Budget](../lean/CommonOutgroup/Budget.lean) | `leaf_count` |
| Extracting a cut (`lem:lower`) | [Cut](../lean/CommonOutgroup/Cut.lean) | `req_anchor`, `req_edge`, `mem_extract`, `extract_separates`, `crossing_display`, `anchor_extra`, `cut_lower` |
| Extracting a cut (`lem:lower`) | [Reduction](../lean/CommonOutgroup/Reduction.lean) | `excludes_empty`, `excludes_demands` |
| Realizing a cut (`lem:witness`) | [Witness](../lean/CommonOutgroup/Witness.lean) | `mem_block`, `anchor_not_block`, `marker_not_block`, `mem_core`, `mem_anchor`, `mem_marker`, `core_disjoint`, `fork_laminar`, `realize_tree`, `display_filter`, `realize_fits`, `anchor_region`, `outside_core` |
| Realizing a cut (`lem:witness`) | [ConsensusCut](../lean/CommonOutgroup/ConsensusCut.lean) | `compatible_demands` |
| Realizing a cut (`lem:witness`) | [Reduction](../lean/CommonOutgroup/Reduction.lean) | `excludes_forced` |
| Cost of the witness (`lem:upper`) | [Budget](../lean/CommonOutgroup/Budget.lean) | `count_region`, `anchor_count`, `outgroup_count`, `residual_bound`, `witness_upper` |
| Threshold and approximation transfer (`thm:transfer`) | [Reduction](../lean/CommonOutgroup/Reduction.lean) | `scale_gap`, `threshold`, `transfer` |
| Local consensus (`thm:consensus`) | [ConsensusCut](../lean/CommonOutgroup/ConsensusCut.lean) | `consensus_family`, `residual_extract`, `consensus_transfer` |

## Definitions and scope

[Defs](../lean/CommonOutgroup/Defs.lean) specifies trees, displays, scores and the common-outgroup graphs. [Instances](../lean/CommonOutgroup/Instances.lean) defines the component recursion, its counts, the cut witnesses and the consensus probes. The generated files use the definition block of Defs in the Challenge namespace for the common-outgroup statements with explicit binders. Other statements use the imported definitions.

The type `Taxon V` is `Option V`. In a common-outgroup instance `none` denotes the outgroup, and in a label-cut instance it denotes the source. For the approximation factors, `baseWeight` is the denominator and `surplus` the additive term in the numerator of the total factor. The additional factor is half the larger of two and the leaf count minus three. The count in `sharp_simultaneous` is oriented. The equality between its consensus intersection and the required set makes both comparison trees feasible.

In the paper, the graph vertex count is one more than `Fintype.card V` in `Graph V C`. The parameters `a` and `r` count anchors and markers per label. The value `scale a r` equals the number of ordered distinct anchor pairs times the marker multiplicity. In `threshold` and `transfer` a discount `P` satisfying `Excludes` contains no anchor pair against a marker. `consensus_transfer` discounts the actual intersection after removing mandatory labels. Total cost uses the empty discount and `forced_iff` identifies feasibility.

The tree model is a laminar family of internal clusters. Ordered triples count each rooted triplet twice. runBUILD describes reachable calls by finite relations. The formal transfer clears rational denominators. Graph and tree representation arguments, runtime and encoding analysis, external Label Cut hardness and its asymptotic consequences, and the Python solver lie outside the formalization.
