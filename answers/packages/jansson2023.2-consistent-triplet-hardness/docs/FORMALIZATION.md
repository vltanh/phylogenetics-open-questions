# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/CompatibleCuts/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/CompatibleCuts/Challenge.lean) imports definitions and the [Solution](../lean/palomar/CompatibleCuts/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `prop:input` | [Input](../lean/CompatibleCuts/Input.lean) | `inputTriplets_card` |
| `prop:input` | [Input](../lean/CompatibleCuts/Input.lean) | `inputScore_eq_score` |
| `prop:input` | [Input](../lean/CompatibleCuts/Input.lean) | `compatible_input` |
| `prop:input` | [Input](../lean/CompatibleCuts/Input.lean) | `occurrences_exact` |
| `prop:input` | [Input](../lean/CompatibleCuts/Input.lean) | `bounded_occurrences` |
| `lem:colors` | [ColorRefinement](../lean/CompatibleCuts/ColorRefinement.lean) | `exists_surjective_refinement` |
| `lem:two` | [TwoNodes](../lean/CompatibleCuts/TwoNodes.lean) | `two_node_extract` |
| `lem:two` | [TwoNodes](../lean/CompatibleCuts/TwoNodes.lean) | `two_node_construct` |
| `lem:many` | [ManyNodes](../lean/CompatibleCuts/ManyNodes.lean) | `many_node_extract` |
| `lem:many` | [ManyNodes](../lean/CompatibleCuts/ManyNodes.lean) | `many_node_construct` |
| `thm:main` | [Main](../lean/CompatibleCuts/Main.lean) | `two_node_threshold` |
| `thm:main` | [Main](../lean/CompatibleCuts/Main.lean) | `many_node_threshold` |
| `thm:main` | [Main](../lean/CompatibleCuts/Main.lean) | `one_node_optimum` |
| `thm:main` | [Main](../lean/CompatibleCuts/Main.lean) | `two_node_optimum` |
| `thm:main` | [Main](../lean/CompatibleCuts/Main.lean) | `many_node_optimum` |
| `lem:lca` | [Hierarchy](../lean/CompatibleCuts/Hierarchy.lean) | `pair_minimum_exists` |
| `lem:lca` | [Hierarchy](../lean/CompatibleCuts/Hierarchy.lean) | `displayed_pair_separates` |
| `lem:tags` | [Balance](../lean/CompatibleCuts/Balance.lean) | `destination_card` |
| `lem:tags` | [Balance](../lean/CompatibleCuts/Balance.lean) | `tag_load` |
| `lem:tags` | [Balance](../lean/CompatibleCuts/Balance.lean) | `balanced_tags` |
| `lem:ports` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tag_separates` |
| `lem:ports` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tags_on_blocks` |
| `lem:ports` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tag_blocks_score` |
| `lem:ports` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tagged_compatible` |
| `thm:balanced` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tagged_two_extract` |
| `thm:balanced` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tagged_many_extract` |
| `thm:balanced` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tagged_two_optimum` |
| `thm:balanced` | [Tagged](../lean/CompatibleCuts/Tagged.lean) | `tagged_many_optimum` |
| `lem:palette` | [Palette](../lean/CompatibleCuts/Palette.lean) | `palette_decode` |
| `lem:palette` | [Palette](../lean/CompatibleCuts/Palette.lean) | `edge_upper` |
| `lem:palette` | [Palette](../lean/CompatibleCuts/Palette.lean) | `edge_paint` |
| `thm:bounded` | [Palette](../lean/CompatibleCuts/Palette.lean) | `palette_extract` |
| `thm:bounded` | [Palette](../lean/CompatibleCuts/Palette.lean) | `palette_construct` |
| `thm:bounded` | [Palette](../lean/CompatibleCuts/Palette.lean) | `palette_optimum` |
| `lem:ports` | [Balance](../lean/CompatibleCuts/Balance.lean) | `tagged_inputs` |

Lean verifies the finite hierarchy model, tagged triplets, upper bounds for arbitrary trees, cut constructions, optimal scores and palette block inequalities. The graph interpretation of block indices, degree and size estimates, classical complexity results and approximation class implications are in the paper.
