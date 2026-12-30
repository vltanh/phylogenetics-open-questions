# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/VisibleObstruction/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/VisibleObstruction/Challenge.lean) imports definitions and the [Solution](../lean/palomar/VisibleObstruction/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `witness_valid` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `witness_reticulation_visible` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `exactly_two_reticulations` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `witness_not_tree_child` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `witness_display` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `witness_displays_inputs` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `common_cluster_in_inputs` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `distinct_inputs` |
| `lem:graph` | [Graph](../lean/VisibleObstruction/Graph.lean) | `input_rf_distances` |
| `lem:capacity` | [Graph](../lean/VisibleObstruction/Graph.lean) | `display_count_bound` |
| `lem:capacity` | [MetricCapacity](../lean/VisibleObstruction/MetricCapacity.lean) | `rf_triangle` |
| `lem:capacity` | [MetricCapacity](../lean/VisibleObstruction/MetricCapacity.lean) | `zero_bit_error_lower` |
| `lem:capacity` | [MetricCapacity](../lean/VisibleObstruction/MetricCapacity.lean) | `one_bit_error_lower` |
| `lem:capacity` | [MetricCapacity](../lean/VisibleObstruction/MetricCapacity.lean) | `weighted_lower` |
| `lem:rigid` | [Graph](../lean/VisibleObstruction/Graph.lean) | `witness_not_separated` |
| `lem:rigid` | [Graph](../lean/VisibleObstruction/Graph.lean) | `no_long_order_path` |
| `lem:rigid` | [Graph](../lean/VisibleObstruction/Graph.lean) | `all_order_sequences_fixed` |
| `lem:rigid` | [Graph](../lean/VisibleObstruction/Graph.lean) | `no_separated_reordering` |
| `prop:orchard` | [Orchard](../lean/VisibleObstruction/Orchard.lean) | `orchard_states_valid` |
| `prop:orchard` | [Orchard](../lean/VisibleObstruction/Orchard.lean) | `orchard_complete_reduction` |
| `prop:orchard` | [Main](../lean/VisibleObstruction/Main.lean) | `witness_is_orchard` |
| `thm:opt` | [Main](../lean/VisibleObstruction/Main.lean) | `networkCost_attained` |
| `thm:opt` | [Main](../lean/VisibleObstruction/Main.lean) | `at_least_two_reticulations` |
| `thm:opt` | [Main](../lean/VisibleObstruction/Main.lean) | `exact_network_optimum` |
| `thm:opt` | [Main](../lean/VisibleObstruction/Main.lean) | `source_optimal_iff` |
| `cor:negative` | [Main](../lean/VisibleObstruction/Main.lean) | `unit_weight_counterexample` |
| `cor:negative` | [Rigidity](../lean/VisibleObstruction/Rigidity.lean) | `essential_incoming` |
| `cor:negative` | [Rigidity](../lean/VisibleObstruction/Rigidity.lean) | `rigid_optimum` |
| `thm:sep` | [Main](../lean/VisibleObstruction/Main.lean) | `separated_optimum` |
| `thm:sep` | [Main](../lean/VisibleObstruction/Main.lean) | `consensus_nearest` |
| `thm:votes` | [Voting](../lean/VisibleObstruction/Voting.lean) | `vote_sum` |
| `thm:votes` | [Voting](../lean/VisibleObstruction/Voting.lean) | `majority_exact` |
| `thm:votes` | [Voting](../lean/VisibleObstruction/Voting.lean) | `omissions_paid` |
| `thm:votes` | [Consensus](../lean/VisibleObstruction/Consensus.lean) | `best_decoder` |
| `thm:budget` | [Consensus](../lean/VisibleObstruction/Consensus.lean) | `nearest_budget` |
| `thm:budget` | [Consensus](../lean/VisibleObstruction/Consensus.lean) | `tight_consensus` |

Lean checks the graph, displayed clades, essential arcs, orchard reductions, rigidity, exact cost, separated competitor, nearest displays, and voting bound. The grafting argument for larger leaf sets belongs to the paper.
