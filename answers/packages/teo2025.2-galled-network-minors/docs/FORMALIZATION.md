# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/GalledMinors/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/GalledMinors/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/GalledMinors/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Intersection in a bag tree (`lem:subtrees`) | [Subtrees](../lean/GalledMinors/Subtrees.lean) | `hit_splice`, `overlap_parts`, `runs_union`, `runs_of_pairs`, `bag_helly` |
| Clique-minor bound (`thm:minor`) | [MinorWidth](../lean/GalledMinors/MinorWidth.lean) | `path_predicate`, `connected_trace`, `minor_bound`, `width_attained`, `width_min`, `width_mono`, `treewidth_minor` |
| Restricting and joining bags (`lem:patch`) | [Patches](../lean/GalledMinors/Patches.lean) | `occurs_patch`, `patch_hit`, `patch_runs`, `patch_linked`, `patch_ready`, `splice_ready`, `runs_false`, `restricted_mem`, `restrict_ready`, `squeeze_mem`, `squeeze_ready` |
| Adding a parent edge (`lem:attach`) | [Attachment](../lean/GalledMinors/Attachment.lean) | `tripod_mem`, `tripod_ready`, `attachment_ready`, `retrofit_ready`, `retained_pair`, `add_marriage` |
| The descendant cut (`lem:cuts`) | [Cuts](../lean/GalledMinors/Cuts.lean) | `root_not_hybrid`, `two_parents`, `hybrid_child`, `binary_bicombining`, `outside_parent`, `mismatch_hybrid`, `tree_edge_side`, `tree_walk_side`, `galled_cuts`, `root_path_outside`, `touches_inside`, `mismatch_blob`, `blob_cuts`, `child_cut`, `path_uses_child`, `blob_criterion` |
| The width floor (`lem:cycle`) | [CycleWidth](../lean/GalledMinors/CycleWidth.lean) | `parent_route`, `first_contact`, `cycle_bag`, `hybrid_width` |
| Width under partial and full moralization (`thm:equality`) | [MoralWidth](../lean/GalledMinors/MoralWidth.lean) | `moral_contains`, `marriage_cases`, `step_width`, `partial_width`, `moral_width`, `exact_treewidth`, `blob_treewidth`, `galled_treewidth` |
| The binary witnesses (`lem:family`) | [Local](../lean/GalledMinors/Local.lean) | `slots_pos`, `serial_val`, `target_left`, `target_right`, `left_ne_right`, `target_fibre`, `arc_to_port`, `arc_to_bud`, `arc_to_hybrid`, `arc_to_tip`, `arc_from_port`, `arc_from_hybrid`, `bud_leaf`, `tip_leaf`, `tail_leaf`, `atMostOne_not_two`, `not_hybrid_spine`, `not_hybrid_port`, `not_hybrid_bud`, `not_hybrid_tip`, `not_hybrid_tail`, `is_hybrid`, `hybrid_iff`, `one_parent_port`, `one_parent_bud`, `one_parent_tip`, `one_parent_spine`, `one_parent_tail`, `port_two_children`, `hybrid_one_child`, `spine_two_children`, `rank_increases`, `acyclic`, `root_no_parent` |
| The binary witnesses (`lem:family`) | [Network](../lean/GalledMinors/Network.lean) | `nonroot_parent`, `all_reachable`, `binary_network`, `tree_child`, `time_respects_arcs`, `temporal`, `common_leaf_time`, `contemporaneous_temporal`, `hybrid_children_are_leaves`, `no_hybrid_ancestor`, `spine_chain`, `reverse_reach`, `treeEdgeAvoid_symm`, `root_to_port_tree_edges`, `galled` |
| The binary witnesses (`lem:family`) | [Counts](../lean/GalledMinors/Counts.lean) | `vertex_count`, `hybrid_count`, `leaf_count` |
| Complete-minor certificates (`lem:certificate`) | [Minors](../lean/GalledMinors/Minors.lean) | `firstSpine_val`, `branch_spine_iff`, `firstSpine_mem`, `serial_spine_mem`, `from_first_spine`, `from_first_to_port`, `from_first_to_member`, `branch_connected`, `branches_disjoint`, `branches_touch`, `moral_of_undirected`, `arbitrary_clique_minors` |
| Unbounded common width (`thm:gap`) | [MoralWidth](../lean/GalledMinors/MoralWidth.lean) | `witness_width`, `unbounded` |
| The fan (`lem:fan`) | [FanStructure](../lean/GalledMinors/FanStructure.lean) | `fan_bud`, `fan_root`, `fan_arm`, `fan_hybrid`, `fan_parent_count`, `fan_multiple`, `fan_children`, `fan_rank`, `fan_structure` |
| Decompositions of the fan (`lem:frame`) | [Frames](../lean/GalledMinors/Frames.lean) | `append_ready`, `arm_bags`, `fan_underlying_frame`, `fan_moral_frame`, `fan_support`, `fan_extend` |
| Exact cost of high indegree in the fan (`thm:fan`) | [FanWidth](../lean/GalledMinors/FanWidth.lean) | `frame_width`, `fan_upper`, `fan_lower`, `fan_widths` |

## Tree decompositions

[WidthDefs](../lean/GalledMinors/WidthDefs.lean) defines a bag tree by joining smaller trees at designated bags. `linked` checks these attachment positions. `runs` expresses connectedness of the occurrences of a bag predicate. `Width` requires the running condition for every vertex, edge and vertex coverage, and bag size at most the proposed width plus one. `treewidth` is the infimum over natural width bounds. `width_attained` verifies attainment on finite graphs.

## Network conditions

[Defs](../lean/GalledMinors/Defs.lean) gives the binary network conditions, the tree-arc hypothesis, clique-minor certificates and the explicit construction. [CutDefs](../lean/GalledMinors/CutDefs.lean) specifies `Bicombining`, `BlobGalled` and the descendant cuts. In `SameBlob` the two walk relations share no edges and touch at most the two common endpoints. A simple cycle supplies the two routes and removing repetitions from the walks recovers a simple cycle.

`partial_width` proves equivalence of all width bounds for a partial moral graph and the underlying graph. `blob_treewidth` and `galled_treewidth` specialize the equality to the two network conditions. `unbounded` constructs the binary witnesses.

[FanDefs](../lean/GalledMinors/FanDefs.lean) uses `Multiple` for indegree at least two. `fan_structure` proves the network and timing assertions and `fan_widths` gives exact treewidth values.

The formal definitions use the common-cycle characterization of membership in a nontrivial blob and recursive joins of finite bag trees. The biological interpretation, likelihood costs and independent elimination program lie outside the kernel proof.
