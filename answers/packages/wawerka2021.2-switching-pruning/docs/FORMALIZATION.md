# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/SwitchingPruning/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/SwitchingPruning/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/SwitchingPruning/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Selected paths (`lem:walk`) | [Avoidance](../lean/SwitchingPruning/Avoidance.lean) | `Walk.trans`, `Walk.mono`, `Walk.last`, `Walk.avoid`, `switching_arc_subgraph`, `switching_root_walk` |
| Prescribed pruning (`thm:avoid`) | [Avoidance](../lean/SwitchingPruning/Avoidance.lean) | `reachable_predecessor`, `reachable_implies_prunable`, `prunable_implies_reachable`, `simultaneous_pruning_iff`, `unavoidable_vertex_iff` |
| Permitted arcs (`lem:allowed`) | [Allowed](../lean/SwitchingPruning/Allowed.lean) | `walk_order`, `arc_nonroot`, `respecting_switching`, `respecting_active`, `active_implies_reaches`, `allowed_iff`, `active_extension`, `active_possible` |
| Sharp local charge (`thm:branch`) | [Branch](../lean/SwitchingPruning/Branch.lean) | `keep_iff`, `keep_prefix`, `keep_suffix`, `unary_iff`, `flag_le_charge`, `flag_sharp`, `retained_on_arc`, `reaches_taxon`, `removal_iff` |
| Sibling criterion (`lem:sibling`) | [Branch](../lean/SwitchingPruning/Branch.lean) | `sibling_flag`, `tree_child_live`, `sibling_visibility` |
| Path splitting (`lem:lca`) | [Route](../lean/SwitchingPruning/Route.lean) | `route_walk`, `route_mono`, `route_of_walk`, `selected_order`, `selected_no_return`, `compare_ancestors`, `first_match`, `selected_unique`, `split_iff_lca`, `split_exists` |
| Traces and assignments (`lem:trace`) | [Embedding](../lean/SwitchingPruning/Embedding.lean) | `trace_exists`, `trace_unique`, `trace_mono`, `route_live`, `trace_retained` |
| Length after suppression (`lem:length`) | [Embedding](../lean/SwitchingPruning/Embedding.lean) | `transit_compressed`, `fee_compressed`, `display_cost` |
| Comparison for a switching (`thm:comparison`) | [Bounds](../lean/SwitchingPruning/Bounds.lean) | `transit_comparison`, `fee_comparison`, `cost_comparison`, `switching_bound` |
| Exactness of a trace (`thm:certificate`) | [Certificate](../lean/SwitchingPruning/Certificate.lean) | `route_used`, `trace_used`, `forced_route`, `forced_trace`, `exact_certificate` |
| Local recurrences (`lem:bellman`) | [Bellman](../lean/SwitchingPruning/Bellman.lean) | `optimum_attained`, `optimum_le`, `finite_min`, `tip_value`, `transit_step`, `advance_sound`, `advance_complete`, `fork_step` |
| Evaluation order (`lem:table`) | [Table](../lean/SwitchingPruning/Table.lean) | `sweep_spec`, `cache_spec`, `row_spec`, `table_spec`, `value_spec` |
| Evaluation of removal tests (`lem:detection`) | [Detection](../lean/SwitchingPruning/Detection.lean) | `reachable_correct`, `single_child_correct`, `charges_correct` |
| Deep-coalescence lower bound (`thm:lower`) | [Result](../lean/SwitchingPruning/Result.lean) | `transit_agrees`, `fee_agrees`, `cost_agrees`, `run_spec`, `lower_bound`, `tight_iff`, `inside_used`, `accept_spec`, `certify_spec` |
| Extending a subdivision (`lem:subdivision`) | [Subdivision](../lean/SwitchingPruning/Subdivision.lean) | `supported_walk`, `active_span`, `select_span`, `extra_above`, `span_switching` |
| Subdivision bound (`thm:span`) | [SpanResult](../lean/SwitchingPruning/SpanResult.lean) | `span_trace`, `span_bound` |
| Network shape (`lem:network`) | [Network](../lean/SwitchingPruning/Network.lean) | `endpointSlot_spec`, `port_arc`, `incidenceParent_arc`, `vertexTag_portParent`, `vertexTag_incidenceParent`, `incidenceParents_ne`, `portParent_eq_incidenceParent`, `arc_retic_ports`, `arc_retic_iff`, `no_arc_to_root`, `arc_mark_parent`, `arc_branch_parent`, `arc_leaf_parent`, `arc_spine_parent`, `spine_outdegree`, `constructed_binary`, `arc_increases`, `incoming_unique_nonretic`, `reticulation_leaf_child` |
| Network shape (`lem:network`) | [Reduction](../lean/SwitchingPruning/Reduction.lean) | `reticulation_visible` |
| Switchings of the construction (`lem:switch`) | [Network](../lean/SwitchingPruning/Network.lean) | `tag_portParent`, `tag_incidenceParent`, `selected_retic_iff`, `selected_nonretic_iff`, `selected_is_switching`, `all_switchings`, `switching_root_connected`, `constructed_root_connected` |
| Independent sets (`thm:independent`) | [Reduction](../lean/SwitchingPruning/Reduction.lean) | `selected_preserves_tag`, `walk_preserves_tag`, `owner_incident`, `mark_reaches_leaf`, `mark_live_iff`, `survivors_eq_used`, `survivors_cover`, `cover_lifts`, `pruned_independent`, `complement_cover`, `independent_lifts`, `prunes_marked_iff`, `marked_joint_pruning_iff`, `each_mark_prunable`, `adjacent_marks_not_jointly_prunable` |
| Weighted objectives (`thm:weighted`) | [Reduction](../lean/SwitchingPruning/Reduction.lean) | `weight_mono`, `weight_unit`, `survival_budget_iff`, `pruning_budget_iff`, `minimum_survival_eq_cover`, `maximum_pruning_eq_independent`, `survival_ratio_transfer`, `pruning_ratio_transfer` |

## Definitions and scope

[Defs](../lean/SwitchingPruning/Defs.lean) defines ranked networks and the cubic incidence construction. [BranchDefs](../lean/SwitchingPruning/BranchDefs.lean) defines active arcs, retained vertices and a taxon-spanning subtree. The label set is the set of taxon leaves. The hypothesis `Sinks` requires each label to be a sink. The converse is used in `removal_iff` to obtain a taxon path below each outgoing arc.

[ScenarioDefs](../lean/SwitchingPruning/ScenarioDefs.lean) records the image of each gene vertex and paths whose lists omit their starting vertices. `Split` requires one empty path or unequal first moves. The distance along a selected path is the length of its subsequence of retained vertices. `Trace.budget` and `Trace.dc` both subtract the gene edge count in the integers.

[DPDefs](../lean/SwitchingPruning/DPDefs.lean) defines the semantic minima and the executable table. `Input.fits` checks that the graph data describe the stated ranked network with a covering topological order. `run` computes the minimum signed trace score and `certify` checks the permitted-arc reachability criterion for a legal trace. `lower_bound` quantifies over every switching. `tight_iff` quantifies over all minimizing traces. A test on a single minimizing trace may miss a different one of equal value.

`Span` uses arcs on paths from the subtree root to labelled taxa with at most one incoming arc at each vertex. The proof of `span_bound` extends a span to a switching and accounts for every extra active arc.

A trace omits the common stem of the gene-root image. The paper interprets these traces in the unfolding, identifies iterative leaf pruning with live paths and analyzes runtime. Linear dominator preprocessing and the NP and APX hardness theorems for cubic graphs are external. The Python implementation uses a dominator tree and recovers a trace. The formalized program uses deletion tests and computes the optimum value.
