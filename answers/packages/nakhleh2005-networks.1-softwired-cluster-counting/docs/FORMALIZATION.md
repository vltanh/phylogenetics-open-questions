# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/SoftwiredCounting/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/SoftwiredCounting/Challenge.lean) imports definitions and the [Solution](../lean/palomar/SoftwiredCounting/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:keys` | [Hierarchy](../lean/SoftwiredCounting/Hierarchy.lean) | `subtree_order` |
| `lem:keys` | [Hierarchy](../lean/SoftwiredCounting/Hierarchy.lean) | `subtree_injective` |
| `lem:keys` | [Hierarchy](../lean/SoftwiredCounting/Hierarchy.lean) | `hierarchy_key` |
| `thm:distinct` | [Hierarchy](../lean/SoftwiredCounting/Hierarchy.lean) | `distinct_count` |
| `lem:forced` | [Witness](../lean/SoftwiredCounting/Witness.lean) | `sole_intersection` |
| `lem:forced` | [Witness](../lean/SoftwiredCounting/Witness.lean) | `forced_mark` |
| `thm:witness` | [Witness](../lean/SoftwiredCounting/Witness.lean) | `witness_criterion` |
| `thm:unique` | [Witness](../lean/SoftwiredCounting/Witness.lean) | `choice_unique` |
| `thm:unique` | [Witness](../lean/SoftwiredCounting/Witness.lean) | `temporal_incomparable` |
| `lem:paths` | [Paths](../lean/SoftwiredCounting/Paths.lean) | `reaches_iff_desc` |
| `lem:paths` | [Paths](../lean/SoftwiredCounting/Paths.lean) | `cluster_membership_iff_path` |
| `lem:paths` | [Paths](../lean/SoftwiredCounting/Paths.lean) | `cluster_nonempty` |
| `lem:compact` | [Contraction](../lean/SoftwiredCounting/Contraction.lean) | `contraction_preserves_cluster_family` |
| `lem:normal` | [Structure](../lean/SoftwiredCounting/Structure.lean) | `arc_clock` |
| `lem:normal` | [Structure](../lean/SoftwiredCounting/Structure.lean) | `leaf_clock` |
| `lem:normal` | [Structure](../lean/SoftwiredCounting/Structure.lean) | `acyclic` |
| `lem:normal` | [Structure](../lean/SoftwiredCounting/Structure.lean) | `tree_parent_unique` |
| `lem:normal` | [Structure](../lean/SoftwiredCounting/Structure.lean) | `no_shortcut` |
| `lem:codes` | [Counting](../lean/SoftwiredCounting/Counting.lean) | `encode_injective` |
| `lem:codes` | [Counting](../lean/SoftwiredCounting/Counting.lean) | `properClusters_eq_image` |
| `thm:count` | [Counting](../lean/SoftwiredCounting/Counting.lean) | `exact_cluster_count` |
| `thm:count` | [Counting](../lean/SoftwiredCounting/Counting.lean) | `root_inclusive_count` |
| `lem:triangle` | [Reduction](../lean/SoftwiredCounting/Reduction.lean) | `triangle_distinct` |
| `lem:triangle` | [Reduction](../lean/SoftwiredCounting/Reduction.lean) | `triangleScore_eq_top_iff` |
| `lem:triangle` | [Reduction](../lean/SoftwiredCounting/Reduction.lean) | `triangle_top_count` |
| `thm:hard` | [Reduction](../lean/SoftwiredCounting/Reduction.lean) | `amplified_partition` |
| `thm:hard` | [Reduction](../lean/SoftwiredCounting/Reduction.lean) | `partition_recovers_independent_sets` |
| `thm:hard` | [Reduction](../lean/SoftwiredCounting/Reduction.lean) | `cluster_count_recovers_independent_sets` |
| `lem:pair` | [Panel](../lean/SoftwiredCounting/Panel.lean) | `pair_select` |
| `lem:pair` | [Panel](../lean/SoftwiredCounting/Panel.lean) | `panel_realization` |
| `lem:pair` | [Panel](../lean/SoftwiredCounting/Panel.lean) | `fixed_output` |
| `thm:row` | [Panel](../lean/SoftwiredCounting/Panel.lean) | `forced_row_bound` |
| `thm:row` | [Panel](../lean/SoftwiredCounting/Panel.lean) | `panel_decode` |
| `lem:signs` | [Formula](../lean/SoftwiredCounting/Formula.lean) | `signed_reconstruction` |
| `lem:signs` | [Formula](../lean/SoftwiredCounting/Formula.lean) | `signed_satisfaction` |
| `lem:signs` | [Formula](../lean/SoftwiredCounting/Formula.lean) | `projected_models` |
| `lem:spine` | [Tapes](../lean/SoftwiredCounting/Tapes.lean) | `side_code_injective` |
| `lem:spine` | [Tapes](../lean/SoftwiredCounting/Tapes.lean) | `local_tape_bound` |
| `lem:spine` | [Tapes](../lean/SoftwiredCounting/Tapes.lean) | `spine_decode` |
| `lem:spine` | [Tapes](../lean/SoftwiredCounting/Tapes.lean) | `routed_decode` |
| `lem:traces` | [Trace](../lean/SoftwiredCounting/Trace.lean) | `marker_row` |
| `lem:traces` | [Trace](../lean/SoftwiredCounting/Trace.lean) | `trace_routes` |
| `thm:projected` | [Formula](../lean/SoftwiredCounting/Formula.lean) | `model_decoder` |
| `thm:projected` | [Trace](../lean/SoftwiredCounting/Trace.lean) | `trace_decoder` |

Lean proves the hierarchy key and multiplicity formula, tree-child membership, distinct parent choices under incomparability, the explicit switching paths and contraction argument, the independent-set decoder and the projected-model decoder for arbitrary interior traces below the marker spines. Realization of the traces by binary fan-outs, general pruning semantics, bit costs and complexity-class foundations are manuscript arguments.
