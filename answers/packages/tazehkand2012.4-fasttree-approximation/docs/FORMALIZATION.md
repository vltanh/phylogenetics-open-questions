# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/FastTree/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/FastTree/Challenge.lean) imports definitions and the [Solution](../lean/palomar/FastTree/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:prefix` | [Order](../lean/FastTree/Order.lean) | `sorted_exists` |
| `lem:prefix` | [Run](../lean/FastTree/Run.lean) | `step_succ` |
| `lem:prefix` | [Run](../lean/FastTree/Run.lean) | `output_singletons` |
| `lem:prefix` | [Run](../lean/FastTree/Run.lean) | `output_isTree` |
| `lem:prefix` | [Run](../lean/FastTree/Run.lean) | `output_displays_iff` |
| `thm:bad` | [Weights](../lean/FastTree/Weights.lean) | `anchor_weight` |
| `thm:bad` | [Weights](../lean/FastTree/Weights.lean) | `main_weight` |
| `thm:bad` | [Weights](../lean/FastTree/Weights.lean) | `main_witness_weight` |
| `thm:bad` | [Weights](../lean/FastTree/Weights.lean) | `anchor_witness_weight` |
| `thm:bad` | [Weights](../lean/FastTree/Weights.lean) | `witnesses_weight` |
| `thm:bad` | [Weights](../lean/FastTree/Weights.lean) | `input_symm` |
| `thm:bad` | [Main](../lean/FastTree/Main.lean) | `input_distinct` |
| `thm:bad` | [Main](../lean/FastTree/Main.lean) | `leaf_union` |
| `thm:bad` | [Main](../lean/FastTree/Main.lean) | `taxon_count` |
| `thm:bad` | [Main](../lean/FastTree/Main.lean) | `goodLevel_injective` |
| `thm:bad` | [Obstruction](../lean/FastTree/Obstruction.lean) | `input_compatible` |
| `thm:bad` | [Obstruction](../lean/FastTree/Obstruction.lean) | `bulk_rejected` |
| `thm:bad` | [Obstruction](../lean/FastTree/Obstruction.lean) | `booster_displayed` |
| `thm:bad` | [Counts](../lean/FastTree/Counts.lean) | `count_bulk` |
| `thm:bad` | [Counts](../lean/FastTree/Counts.lean) | `count_boosters` |
| `thm:bad` | [Counts](../lean/FastTree/Counts.lean) | `booster_twice` |
| `thm:bad` | [Counts](../lean/FastTree/Counts.lean) | `bulk_six` |
| `thm:bad` | [Counts](../lean/FastTree/Counts.lean) | `fasttree_score` |
| `thm:bad` | [Main](../lean/FastTree/Main.lean) | `compatible_optimum` |
| `thm:bad` | [Counts](../lean/FastTree/Counts.lean) | `retained_fraction` |
| `cor:unbounded` | [Main](../lean/FastTree/Main.lean) | `unbounded_approximation` |
| `thm:reflective` | [Reflective](../lean/FastTree/Reflective.lean) | `least_cluster` |
| `thm:reflective` | [Reflective](../lean/FastTree/Reflective.lean) | `reflective_lca_weight` |
| `thm:reflective` | [Reflective](../lean/FastTree/Reflective.lean) | `reflective_crossing_lower` |
| `thm:reflective` | [Reflective](../lean/FastTree/Reflective.lean) | `reflective_preserved` |
| `thm:reflective` | [Reflective](../lean/FastTree/Reflective.lean) | `reflective_exact` |
| `thm:reflective` | [Main](../lean/FastTree/Main.lean) | `exact_reflective_runs` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `orbit_symm` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `orbit_weight` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `orbit_inner` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `orbit_outer` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `zero_run` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `orbit_support` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `orbit_injective` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `orbit_optimum` |
| `thm:zero` | [Orbit](../lean/FastTree/Orbit.lean) | `worst_run` |
| `thm:small` | [Small](../lean/FastTree/Small.lean) | `three_exact` |
| `thm:small` | [Small](../lean/FastTree/Small.lean) | `row_transitive` |
| `thm:small` | [Small](../lean/FastTree/Small.lean) | `four_bound` |
| `thm:small` | [Small](../lean/FastTree/Small.lean) | `four_approximation` |
| `thm:small` | [Small](../lean/FastTree/Small.lean) | `four_sharp` |
| `thm:small` | [Small](../lean/FastTree/Small.lean) | `unused_leaf` |

Lean proves the prefix and display criteria, reflective recovery, the compatible obstruction and a zero-score ranking with its exact optimum. For the small cases Lean bounds competing trees from the relabelled score table and verifies the optimum witnesses. The reduction to the possible initial edges, the graph representation and mutable union operations are explained in the paper.
