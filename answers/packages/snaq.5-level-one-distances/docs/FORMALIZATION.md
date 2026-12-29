# Proof map

[Paper](paper.pdf) · [TeX](paper.tex) · [Audited declarations](theorem-map.tsv) · [Proof references](paper_routes.tsv) · [Scope report](REPORT.md)

Each row of the [declaration table](theorem-map.tsv) gives the manuscript label, source module, library declaration and Comparator theorem. Challenge imports [Statements](../lean/RootedEdgeSupport/Statements.lean). Solution uses the [proof library](../lean/RootedEdgeSupport.lean).

## Mixed graphs and alignment

[GraphModel](../lean/RootedEdgeSupport/GraphModel.lean) names vertices by a taxon or a natural number. A link is either an unordered pair from `Sym2` or an ordered pair. A token adds a copy index. Finite token sets form graphs, and a topology is an orbit under permutations of internal names. [PackingModel](../lean/RootedEdgeSupport/PackingModel.lean) places all occurrences of a key in an initial interval of slots. The formal metric extends to arbitrary finite token sets. Packing gives ordinary multigraph multiplicities.

| Paper | Proof modules | Main steps |
| --- | --- | --- |
| `lem:packing` | [Relabel](../lean/RootedEdgeSupport/Relabel.lean), [Packing](../lean/RootedEdgeSupport/Packing.lean) | `topology_criterion` uses identity, composition and inverse permutations. `preserve_slots` transports packedness. `pack_valid` counts disjoint index intervals and `pack_overlap` intersects them link by link. |
| `th:alignment` | [Alignment](../lean/RootedEdgeSupport/Alignment.lean) | `directed_triangle` bounds a set difference. `align_once` removes one change of names from the orbit minimum. `topology_metric` composes optimal alignments and `alignment_formula` gives the maximum intersection expression. |
| `th:alignment` | [Projection](../lean/RootedEdgeSupport/Projection.lean) | `shared_occurrences` applies the intersection formula to packed graphs. `unsigned_names` shows that forgetting and repacking commute with renaming. `diff_contracts` uses inclusion and cardinality preservation for `forgetting_contracts`. |

## Rooted metrics

[Defs](../lean/RootedEdgeSupport/Defs.lean) gives move paths, the edit-distance infimum, marker data and recursive crown trees. [Model](../lean/RootedEdgeSupport/Model.lean) defines the projection lift, integer budget and orientation inputs.

| Paper | Proof modules | Main steps |
| --- | --- | --- |
| `lem:lifts` | [Metric](../lean/RootedEdgeSupport/Metric.lean) | `edit_metric` uses shortest paths, reversal and concatenation. `charge_test` characterizes the ceiling bound. `lift_metric`, `charge_metric` and `uniform_response` give the rooted formula. |
| `th:root` | [Rooted](../lean/RootedEdgeSupport/Rooted.lean) | `graph_root_metric` specializes the lift. `edit_criterion` turns a unit distance into a witness alignment in both directions. `two_replacements` uses a shared remainder. |
| `lem:orientation` | [Metric](../lean/RootedEdgeSupport/Metric.lean) | `orientation_unique` compares depth predicates. `orientation_recovery` inducts on the tail rank with common entries and adjacency, using indegree at most one. |
| `th:metric` | [Metric](../lean/RootedEdgeSupport/Metric.lean) | `rooted_metric` pulls back along a recoverable marker. `rooting_distance_one` and `marked_move_distance_one` use the corresponding one-step witnesses. `projected_metric` and `projected_move_distance_one` use the projected graph. |
| `th:example` | [NNIModel](../lean/RootedEdgeSupport/NNIModel.lean), [NNI](../lean/RootedEdgeSupport/NNI.lean) | `nni_projection` is the topology calculation with arbitrary common remainder away from the indicated taxa. In one projection the terminal cherry leaves have a common neighbour. In the other, those leaves have distinct neighbours. |
| `th:example` | [Spine](../lean/RootedEdgeSupport/Spine.lean), [Caterpillar](../lean/RootedEdgeSupport/Caterpillar.lean) | `same_comb` preserves spine length and the terminal cherry. `caterpillar_distinct` excludes duplicates. `unmatched` counts each side of the discrepancy used by `caterpillar_nakhleh`. |

## Matching and neighbourhoods

[Counts](../lean/RootedEdgeSupport/Counts.lean) defines key fibres, matched mass, fractional shares and weighted support. [GraphModel](../lean/RootedEdgeSupport/GraphModel.lean) defines cut reachability and the orbit of a patch with a distinguished typed link. In [ScopeModel](../lean/RootedEdgeSupport/ScopeModel.lean), `matched` uses the original edge occurrences under either patch convention.

| Paper | Proof modules | Main steps |
| --- | --- | --- |
| `th:matching` | [Matching](../lean/RootedEdgeSupport/Matching.lean) | `by_key` injects pairs of a given key into either fibre. `extend_pair` would enlarge a maximum matching with an unsaturated key. `matching_multiplicities` gives the optimum and `matching_key_count` its injective case. |
| `th:support` | [Support](../lean/RootedEdgeSupport/Support.lean) | `share_characterization` determines a constant share by the prescribed mass. `support_multiplicities` bounds and sums support. `edge_support_sum` specializes to an injective reference and sample key sets. |
| `th:contexts` | [Context](../lean/RootedEdgeSupport/Context.lean), [Radius](../lean/RootedEdgeSupport/Radius.lean) | `mapped` transports paths and `context_invariance` preserves the key. `restrict_path` keeps each prefix in the larger patch. `subpatch` and `context_refines` restrict the pointed orbit. |
| `th:contexts` | [Scope](../lean/RootedEdgeSupport/Scope.lean), [Invariance](../lean/RootedEdgeSupport/Invariance.lean) | `matching_order` reuses a feasible matching. `agreement_invariance` and `support_invariance` transport each count under independent changes of names. |
| `th:full` | [Radius](../lean/RootedEdgeSupport/Radius.lean), [Scope](../lean/RootedEdgeSupport/Scope.lean) | `context_complete` uses a covering patch with original multiplicities. `radius_exists` bounds the required path lengths on finite connected graphs. `full_match` tests graph isomorphism by existence of a matching pair. |
| `th:edges` | [Cycles](../lean/RootedEdgeSupport/Cycles.lean) | `cycle_key_symmetry` and `orbit_criterion` describe rotation and reversal. `placement_keys_injective` recovers the blob from its block partition and reads the endpoint blocks from its key. |
