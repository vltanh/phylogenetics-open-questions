# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/TripletMin/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/TripletMin/Challenge.lean) states independent definitions and the [Solution](../lean/palomar/TripletMin/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:degree` | [Core](../lean/PartitionIE/Core.lean) | `degree_rigidity` |
| `thm:coefficient` | [Core](../lean/PartitionIE/Core.lean) | `signedPolynomial_eq_covers` |
| `thm:coefficient` | [Core](../lean/PartitionIE/Core.lean) | `coefficient_eq_count` |
| `thm:coefficient` | [Core](../lean/PartitionIE/Core.lean) | `coefficient_pos_iff` |
| `thm:coefficient` | [Core](../lean/PartitionIE/Core.lean) | `algebraicCosts_eq_feasibleCosts` |
| `prop:witness` | [Core](../lean/PartitionIE/Core.lean) | `witness_split_iff` |
| `thm:work` | [Main](../lean/TripletMin/Main.lean) | `component_count_le` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `totalCost_eq_joinScore` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `empty_child_cost` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `local_coefficient_iff` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `stepCosts_eq_algebraicCosts` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `unordered_partition_padding` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `planBlocks_partition` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `proper_partition_card_ge_two` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `joinScore_eq_sum_planBlocks` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `local_plan_iff_unordered_partition` |
| `prop:local` | [Main](../lean/TripletMin/Main.lean) | `local_coefficient_iff_unordered_partition` |
| `thm:work` | [Main](../lean/TripletMin/Main.lean) | `subset_weight_sum` |
| `thm:work` | [Main](../lean/TripletMin/Main.lean) | `finite_work_bound` |
| `thm:work` | [Main](../lean/TripletMin/Main.lean) | `charged_work_bound` |
| `cor:additional` | [Main](../lean/TripletMin/Main.lean) | `additional_order_iff` |
| `cor:additional` | [Main](../lean/TripletMin/Main.lean) | `additional_equality_iff` |
| `lem:tree` | [Trees](../lean/TripletMin/Trees.lean) | `tree_legal` |
| `lem:tree` | [Trees](../lean/TripletMin/Trees.lean) | `root_count` |
| `lem:tree` | [Trees](../lean/TripletMin/Trees.lean) | `triple_unique` |
| `lem:tree` | [Trees](../lean/TripletMin/Trees.lean) | `resolution_bound` |
| `lem:tree` | [Trees](../lean/TripletMin/Trees.lean) | `root_feasible` |
| `lem:components` | [Components](../lean/TripletMin/Components.lean) | `enumeration` |
| `lem:components` | [Components](../lean/TripletMin/Components.lean) | `closed_iff` |
| `lem:components` | [Components](../lean/TripletMin/Components.lean) | `merge_split` |
| `lem:components` | [Components](../lean/TripletMin/Components.lean) | `split_lift` |
| `thm:entry` | [Exact](../lean/TripletMin/Exact.lean) | `entry_le` |
| `thm:entry` | [Exact](../lean/TripletMin/Exact.lean) | `decision_split` |
| `thm:exact` | [Exact](../lean/TripletMin/Exact.lean) | `table_correct` |
| `thm:exact` | [Exact](../lean/TripletMin/Exact.lean) | `optimum` |
| `thm:work` | [Packing](../lean/TripletMin/Packing.lean) | `local_work` |
| `thm:packing` | [Packing](../lean/TripletMin/Packing.lean) | `cells_union` |
| `thm:packing` | [Packing](../lean/TripletMin/Packing.lean) | `work_union` |
| `thm:packing` | [Packing](../lean/TripletMin/Packing.lean) | `work_triple` |
| `thm:packing` | [Packing](../lean/TripletMin/Packing.lean) | `packing_bound` |

Lean verifies the inductive display rule, feasibility under root splits, the component correspondence, the weighted polynomial identity, membership decisions, the capped optimum with infeasibility, and the finite work inequalities. The bit cost, packing tightness, local consensus preprocessing and extraction of an executable tree are treated in the paper. Python tests check the implementation independently.
