# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/LeafBudget/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/LeafBudget/Challenge.lean) imports definitions and the [Solution](../lean/palomar/LeafBudget/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:restriction` | [Hierarchy](../lean/LeafBudget/Hierarchy.lean) | `restriction_tree` |
| `lem:restriction` | [Hierarchy](../lean/LeafBudget/Hierarchy.lean) | `restriction_display` |
| `thm:hypergraph` | [Hierarchy](../lean/LeafBudget/Hierarchy.lean) | `caterpillar_tree` |
| `thm:identity` | [Main](../lean/LeafBudget/Main.lean) | `score_le_mass` |
| `thm:identity` | [Main](../lean/LeafBudget/Main.lean) | `compatible_restriction_score` |
| `thm:identity` | [Main](../lean/LeafBudget/Main.lean) | `compatible_budget_threshold` |
| `thm:identity` | [Main](../lean/LeafBudget/Main.lean) | `compatible_optimizer` |
| `thm:identity` | [Main](../lean/LeafBudget/Main.lean) | `weighted_transfer` |
| `thm:hypergraph` | [Main](../lean/LeafBudget/Main.lean) | `hypergraph_realization` |
| `thm:hypergraph` | [Main](../lean/LeafBudget/Main.lean) | `oriented_support` |
| `thm:hypergraph` | [Main](../lean/LeafBudget/Main.lean) | `orientation_mass` |
| `thm:hypergraph` | [Main](../lean/LeafBudget/Main.lean) | `support_unique` |
| `thm:graph` | [Outgroup](../lean/LeafBudget/Outgroup.lean) | `outgroup_tree` |
| `thm:graph` | [Outgroup](../lean/LeafBudget/Outgroup.lean) | `outgroup_compatible` |
| `thm:graph` | [Outgroup](../lean/LeafBudget/Outgroup.lean) | `outgroup_mass` |
| `thm:graph` | [Outgroup](../lean/LeafBudget/Outgroup.lean) | `absent_outgroup_zero` |
| `thm:graph` | [Outgroup](../lean/LeafBudget/Outgroup.lean) | `lift_unlift` |
| `thm:graph` | [Outgroup](../lean/LeafBudget/Outgroup.lean) | `unlift_card` |
| `thm:graph` | [Outgroup](../lean/LeafBudget/Outgroup.lean) | `outgroup_positive_threshold` |
| `lem:fork` | [Binary](../lean/LeafBudget/Binary.lean) | `fork_tree` |
| `lem:fork` | [Binary](../lean/LeafBudget/Binary.lean) | `fork_display` |
| `lem:fork` | [Binary](../lean/LeafBudget/Binary.lean) | `fork_score` |
| `lem:fork` | [Binary](../lean/LeafBudget/Binary.lean) | `refine_root` |
| `lem:fork` | [Binary](../lean/LeafBudget/Binary.lean) | `score_mono` |
| `thm:binary` | [Binary](../lean/LeafBudget/Binary.lean) | `binary_step` |
| `thm:binary` | [Binary](../lean/LeafBudget/Binary.lean) | `binary_leaf` |
| `lem:peel` | [Peel](../lean/LeafBudget/Peel.lean) | `first_sum` |
| `lem:peel` | [Peel](../lean/LeafBudget/Peel.lean) | `lost_sum` |
| `lem:peel` | [Peel](../lean/LeafBudget/Peel.lean) | `good_first` |
| `lem:peel` | [Peel](../lean/LeafBudget/Peel.lean) | `peeled_weight` |
| `lem:peel` | [Peel](../lean/LeafBudget/Peel.lean) | `one_third` |
| `thm:approx` | [Peel](../lean/LeafBudget/Peel.lean) | `approximate` |
| `lem:glue` | [Glue](../lean/LeafBudget/Glue.lean) | `full_pad` |
| `lem:glue` | [Glue](../lean/LeafBudget/Glue.lean) | `full_strip` |
| `lem:glue` | [Glue](../lean/LeafBudget/Glue.lean) | `full_trace` |
| `lem:glue` | [Glue](../lean/LeafBudget/Glue.lean) | `trace_twice` |
| `lem:glue` | [Glue](../lean/LeafBudget/Glue.lean) | `extrema` |
| `lem:glue` | [Glue](../lean/LeafBudget/Glue.lean) | `splice_laminar` |
| `lem:glue` | [Glue](../lean/LeafBudget/Glue.lean) | `amalgamate` |
| `lem:join` | [Rows](../lean/LeafBudget/Rows.lean) | `bag_value` |
| `lem:join` | [Rows](../lean/LeafBudget/Rows.lean) | `forget` |
| `lem:join` | [Rows](../lean/LeafBudget/Rows.lean) | `join_iff` |
| `lem:join` | [Rows](../lean/LeafBudget/Rows.lean) | `trace_display` |
| `lem:join` | [Rows](../lean/LeafBudget/Rows.lean) | `local_score` |
| `lem:join` | [Rows](../lean/LeafBudget/Rows.lean) | `score_union` |
| `lem:join` | [Rows](../lean/LeafBudget/Rows.lean) | `erase_nil` |
| `thm:table` | [Dynamic](../lean/LeafBudget/Dynamic.lean) | `tables` |
| `thm:table` | [Dynamic](../lean/LeafBudget/Dynamic.lean) | `budget_threshold` |
| `thm:table` | [Dynamic](../lean/LeafBudget/Dynamic.lean) | `budget_max` |
| `thm:approx` | [Orient](../lean/LeafBudget/Orient.lean) | `same_support` |
| `thm:approx` | [Orient](../lean/LeafBudget/Orient.lean) | `representatives` |
| `thm:approx` | [Orient](../lean/LeafBudget/Orient.lean) | `orient_approx` |

Lean verifies budget thresholds and attained maxima, gluing of hierarchies, the bag operations, the binary split recurrence, weighted peeling, approximation transfer and compatible reductions. The correspondence with graph decompositions, operation counts, implementation and external hardness and approximation theorems are treated in the paper.
