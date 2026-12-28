# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/BiconvexInput/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/BiconvexInput/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/BiconvexInput/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Shape of an interval order (`lem:shape`) | [EndpointOrder](../lean/BiconvexInput/EndpointOrder.lean) | `columns_iff`, `shape_columns`, `prefix_side`, `prefix_convex`, `columns_shape` |
| Endpoint criterion (`thm:criterion`) | [Sufficiency](../lean/BiconvexInput/Sufficiency.lean) | `choose_anchors`, `endpoint_injective`, `endpoint_blocks`, `endpoint_shape`, `endpoint_order`, `endpoint_criterion` |
| Endpoint criterion (`thm:criterion`) | [Necessity](../lean/BiconvexInput/Necessity.lean) | `outer_end`, `shape_obstruction` |
| Scheduling certificate (`lem:schedule`) | [Schedule](../lean/BiconvexInput/Schedule.lean) | `first_available`, `greedy_step`, `greedy_schedule` |
| Backward cover sweep (`thm:cover`) | [Sweep](../lean/BiconvexInput/Sweep.lean) | `mark_rule`, `marked_owner`, `sweep_covers`, `sweep_size`, `schedule_bound`, `compact_cover` |
| Distinct changed locations (`lem:queries`) | [Queries](../lean/BiconvexInput/Queries.lean) | `transcript_stability`, `eval_eq_of_unqueried`, `deterministic_query_bound`, `randomized_query_bound` |
| Graph certificates (`lem:cert`) | [Graphs](../lean/BiconvexInput/Graphs.lean) | `connected_of_hub`, `connected_mono`, `matching_lower_bound` |
| Graph certificates (`lem:cert`) | [Dense](../lean/BiconvexInput/Dense.lean) | `cover_unique` |
| Sparse connected graphs (`lem:entry`) | [Graphs](../lean/BiconvexInput/Graphs.lean) | `coverBase_connected`, `coverPlus_connected`, `coverBase_chain`, `coverPlus_chain`, `coverBase_biconvex`, `specialRank_injective`, `coverPlus_biconvex`, `coverBase_number`, `coverPlus_number`, `recognitionBase_biconvex`, `recognitionBase_connected`, `recognitionPlus_connected`, `six_cycle_obstruction`, `recognitionPlus_not_biconvex`, `approximation_gap` |
| Sparse connected graphs (`lem:entry`) | [Main](../lean/BiconvexInput/Main.lean) | `cover_family`, `recognition_family` |
| Individual adjacency entries (`thm:entry`) | [Main](../lean/BiconvexInput/Main.lean) | `coverCell_injective`, `recognitionCell_injective`, `cover_oneChange`, `recognition_oneChange`, `cover_deterministic_bound`, `recognition_deterministic_bound`, `cover_randomized_bound`, `recognition_randomized_bound` |
| Hidden sequence entry (`thm:sites`) | [Sites](../lean/BiconvexInput/Sites.lean) | `separate_sites`, `cross_conflict`, `conflict_graph`, `site_injective`, `site_change`, `sequence_deterministic`, `sequence_randomized` |
| Hidden sequence entry (`thm:sites`) | [SiteGraphs](../lean/BiconvexInput/SiteGraphs.lean) | `cover_sites`, `recognition_sites` |
| A degree-preserving switch (`lem:twins`) | [Lists](../lean/BiconvexInput/Lists.lean) | `labels_injective`, `row_neighbors`, `col_neighbors`, `list_degrees`, `twin_connected` |
| A degree-preserving switch (`lem:twins`) | [Recognition](../lean/BiconvexInput/Recognition.lean) | `cycle_obstruction`, `toggle_not_biconvex`, `blank_biconvex` |
| A degree-preserving switch (`lem:twins`) | [Probe](../lean/BiconvexInput/Probe.lean) | `switched_answers` |
| Sorted neighbor probes (`thm:sorted`) | [Recognition](../lean/BiconvexInput/Recognition.lean) | `toggle_change`, `list_deterministic`, `list_randomized` |
| Sorted neighbor probes (`thm:sorted`) | [Probe](../lean/BiconvexInput/Probe.lean) | `read_entry`, `probe_cell`, `probe_simulation`, `sorted_list_bound`, `sorted_list_randomized` |
| Staircase graphs (`thm:stair`) | [Stair](../lean/BiconvexInput/Stair.lean) | `consistent_graph`, `stair_order`, `stair_biconvex`, `stair_diagonal`, `switch_rows` |
| Staircase graphs (`thm:stair`) | [Shift](../lean/BiconvexInput/Shift.lean) | `shifted_biconvex`, `stair_cover`, `shifted_upper`, `shifted_matching`, `shifted_cover` |
| Staircase graphs (`thm:stair`) | [Connected](../lean/BiconvexInput/Connected.lean) | `band_connected`, `stair_connected`, `shifted_connected` |
| List prefixes (`lem:ports`) | [Ports](../lean/BiconvexInput/Ports.lean) | `ports_disjoint`, `point_bounds`, `padding_bounds`, `padding_disjoint`, `front_injective`, `padding_near`, `switch_difference` |
| List prefixes (`lem:ports`) | [Prefixes](../lean/BiconvexInput/Prefixes.lean) | `port_changes`, `untouched`, `port_neighbors`, `front_neighbors`, `same_remainder` |
| Permutation bound (`lem:exchange`) | [Exchange](../lean/BiconvexInput/Exchange.lean) | `missed_change`, `exchange_involutive`, `exchange_hit`, `exchange_bound`, `exchange_row`, `trail_bound`, `layout_bound` |
| Minimum cover with arbitrary list order (`thm:hidden`) | [Hidden](../lean/BiconvexInput/Hidden.lean) | `required_hit`, `permutation_average`, `hidden_randomized`, `hidden_deterministic` |
| Minimum cover with arbitrary list order (`thm:hidden`) | [Dense](../lean/BiconvexInput/Dense.lean) | `hidden_certificate`, `list_cover_lower` |

## Endpoint algorithms

[EndpointDefs](../lean/BiconvexInput/EndpointDefs.lean) defines the bridge condition, extrema with ties, the forced outer rows, strict rises and the integer key for the row order. `endpoint_criterion` quantifies over all candidate orders, even those that permute the supplied columns. [CoverDefs](../lean/BiconvexInput/CoverDefs.lean) defines the scheduling invariant, the least marking relation and the output vertex sets. The scheduling certificate suffices for the cover proof. The greedy extension theorem constructs such a certificate.

## Individual entries and neighbor probes

[Defs](../lean/BiconvexInput/Defs.lean) defines ranks, covers, the sparse graphs and binary decision trees. [SiteDefs](../lean/BiconvexInput/SiteDefs.lean) builds binary records indexed by vertices and edges. [SwitchDefs](../lean/BiconvexInput/SwitchDefs.lean) and [ProbeDefs](../lean/BiconvexInput/ProbeDefs.lean) give sorted neighbor labels, pair tests, adaptive list probes and their binary simulation. Probes with input-independent answers, including the hub list, can be resolved without a read.

For minimum cover, [StairDefs](../lean/BiconvexInput/StairDefs.lean) gives inclusive endpoints. [PortDefs](../lean/BiconvexInput/PortDefs.lean) indexes the affected rows and columns, their prefixes and the common remainders. [ScanDefs](../lean/BiconvexInput/ScanDefs.lean) defines a query tree on these prefixes. Its trail records the group and the token read, with repetitions. `list_cover_lower` assumes correctness in terms of `CoverNumber` and concludes a baseline lower bound for some layout.

The endpoint proofs cover nonempty rows and use the bridge property for recognition necessity. Component splitting, isolated vertices, integer buckets, block masks and amortized word RAM costs are described in the paper. For the cover lower bound Lean counts probes to the varying prefixes. The paper answers probes to the common remainders for free. The Python implementation and cited algorithms are outside the kernel.
