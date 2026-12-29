# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/FalseBridge/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/FalseBridge/Challenge.lean) imports definitions and the [Solution](../lean/palomar/FalseBridge/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `binary_degrees` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `clock_positive` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `positive_parameters` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `inheritance_normalized` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `graph_connected` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `bridge_certificate` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `core_certificate` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `switching_paths` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `displayed_table` |
| `thm:model` | [Graph](../lean/FalseBridge/Graph.lean) | `switching_four_point` |
| `thm:model` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `coalescent_table` |
| `thm:model` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `cf_probability` |
| `thm:model` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `cut_rows` |
| `thm:model` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `cut_majority_gap` |
| `thm:model` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `blob_minimum_gap` |
| `thm:model` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `no_quartet_anomalies` |
| `thm:model` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `population_distance` |
| `thm:model` | [Margin](../lean/FalseBridge/Margin.lean) | `sharp_blob_margin` |
| `thm:failure` | [Ordering](../lean/FalseBridge/Ordering.lean) | `selection_trace` |
| `thm:failure` | [Ordering](../lean/FalseBridge/Ordering.lean) | `cluster_transition_trace` |
| `thm:failure` | [Ordering](../lean/FalseBridge/Ordering.lean) | `expansion_trace` |
| `thm:failure` | [Ordering](../lean/FalseBridge/Ordering.lean) | `canonical_order` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `design_entries` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `projection_certificate` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `projection_value_real` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `inverse_roundtrip` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `objective_gap` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `projection_optimal` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `projection_unique` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `projection_bridges` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `input_conflict` |
| `thm:failure` | [Projection](../lean/FalseBridge/Projection.lean) | `noncircular_certificate` |
| `thm:failure` | [Main](../lean/FalseBridge/Main.lean) | `finite_failure` |
| `prop:stable` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `minimum_stable` |
| `prop:stable` | [Coalescent](../lean/FalseBridge/Coalescent.lean) | `decisions_stable` |
| `thm:cut` | [Cut](../lean/FalseBridge/Cut.lean) | `row_payment` |
| `thm:cut` | [Cut](../lean/FalseBridge/Cut.lean) | `row_bound` |
| `thm:cut` | [Cut](../lean/FalseBridge/Cut.lean) | `matrix_cut` |
| `thm:cut` | [Cut](../lean/FalseBridge/Cut.lean) | `cut_characterization` |
| `thm:cut` | [Cut](../lean/FalseBridge/Cut.lean) | `representation_invariant` |
| `thm:cut` | [Margin](../lean/FalseBridge/Margin.lean) | `matrix_deficit` |
| `prop:gap` | [Margin](../lean/FalseBridge/Margin.lean) | `row_gap` |
| `prop:gap` | [Margin](../lean/FalseBridge/Margin.lean) | `cut_threshold` |
| `lem:laminar` | [Closure](../lean/FalseBridge/Closure.lean) | `pair_closure` |
| `lem:laminar` | [Closure](../lean/FalseBridge/Closure.lean) | `pair_laminar` |
| `lem:laminar` | [Closure](../lean/FalseBridge/Closure.lean) | `pair_generation` |
| `thm:recovery` | [Recovery](../lean/FalseBridge/Recovery.lean) | `anchored_exclusive` |
| `thm:recovery` | [Recovery](../lean/FalseBridge/Recovery.lean) | `anchored_closed` |
| `thm:recovery` | [Recovery](../lean/FalseBridge/Recovery.lean) | `recover_by_pairs` |
| `cor:audit` | [Recovery](../lean/FalseBridge/Recovery.lean) | `contraction_audit` |
| `cor:audit` | [Margin](../lean/FalseBridge/Margin.lean) | `example_cut_audit` |
| `cor:audit` | [Margin](../lean/FalseBridge/Margin.lean) | `example_saturation` |

Lean proves the finite graph and coalescent calculations, the canonical ordering trace, real projection uniqueness, decision margins, cut deficit and threshold, representation invariance, closure search, exact recovery from a feasible representation and the conditional contraction test. The paper gives the chronological interpretation, continuity, sampling argument, counting formulas, graph hypotheses and rational LP complexity. The alternate tie search and simplex implementation have separate exact tests.
