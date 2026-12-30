# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/BinetCounts/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/BinetCounts/Challenge.lean) imports definitions and the [Solution](../lean/palomar/BinetCounts/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:parallel` | [Structure](../lean/BinetCounts/Structure.lean) | `parallel_forward` |
| `thm:parallel` | [Structure](../lean/BinetCounts/Structure.lean) | `parallel_reverse` |
| `thm:parallel` | [Structure](../lean/BinetCounts/Structure.lean) | `parallel_forests` |
| `thm:parallel` | [Structure](../lean/BinetCounts/Structure.lean) | `parallel_components` |
| `thm:serial` | [Structure](../lean/BinetCounts/Structure.lean) | `serial_forward` |
| `thm:serial` | [Structure](../lean/BinetCounts/Structure.lean) | `serial_reverse` |
| `thm:serial` | [Structure](../lean/BinetCounts/Structure.lean) | `serial_valid_equivalence` |
| `thm:signature` | [Structure](../lean/BinetCounts/Structure.lean) | `signature_algebra` |
| `thm:signature` | [Structure](../lean/BinetCounts/Structure.lean) | `serial_signature` |
| `prop:cut` | [Structure](../lean/BinetCounts/Structure.lean) | `ordinary_atom_no_cut` |
| `prop:cut` | [Structure](../lean/BinetCounts/Structure.lean) | `side_atom_no_cut` |
| `thm:insertion` | [Structure](../lean/BinetCounts/Structure.lean) | `tree_slots` |
| `thm:insertion` | [Structure](../lean/BinetCounts/Structure.lean) | `graft_recovery` |
| `thm:insertion` | [Structure](../lean/BinetCounts/Structure.lean) | `graft_injective` |
| `thm:insertion` | [Structure](../lean/BinetCounts/Structure.lean) | `graft_ordered` |
| `prop:forest` | [Structure](../lean/BinetCounts/Structure.lean) | `forest_slots` |
| `thm:bracketing` | [Structure](../lean/BinetCounts/Structure.lean) | `bracketing_root` |
| `thm:bracketing` | [Structure](../lean/BinetCounts/Structure.lean) | `bracketing_base` |
| `thm:bracketing` | [Structure](../lean/BinetCounts/Structure.lean) | `bracketing_finite` |
| `thm:bracketing` | [Structure](../lean/BinetCounts/Structure.lean) | `bracketing_empty` |
| `thm:bracketing` | [Structure](../lean/BinetCounts/Structure.lean) | `bracketing_cardinality` |
| `thm:bracketing` | [Structure](../lean/BinetCounts/Structure.lean) | `bracketing_cardinality_base` |
| `thm:trees` | [Deletion](../lean/BinetCounts/Deletion.lean) | `delete_largest` |
| `thm:trees` | [Multiplicity](../lean/BinetCounts/Multiplicity.lean) | `graft_on` |
| `thm:trees` | [Multiplicity](../lean/BinetCounts/Multiplicity.lean) | `ungraft_on` |
| `thm:trees` | [Multiplicity](../lean/BinetCounts/Multiplicity.lean) | `tree_count` |
| `thm:roots` | [RootCuts](../lean/BinetCounts/RootCuts.lean) | `root_choices` |
| `thm:roots` | [RootCuts](../lean/BinetCounts/RootCuts.lean) | `forest_choices` |
| `thm:roots` | [RootCuts](../lean/BinetCounts/RootCuts.lean) | `side_choices` |
| `thm:full` | [Count](../lean/BinetCounts/Count.lean) | `table_correct` |
| `thm:full` | [Count](../lean/BinetCounts/Count.lean) | `network_count` |
| `thm:full` | [Count](../lean/BinetCounts/Count.lean) | `networkAt_iff` |
| `thm:full` | [Count](../lean/BinetCounts/Count.lean) | `count_iff` |
| `lem:walk` | [Walk](../lean/BinetCounts/Walk.lean) | `walk_shift` |
| `lem:walk` | [Walk](../lean/BinetCounts/Walk.lean) | `renew_left` |
| `lem:walk` | [Walk](../lean/BinetCounts/Walk.lean) | `renew_right` |
| `lem:walk` | [Walk](../lean/BinetCounts/Walk.lean) | `walk_recurrence` |
| `thm:walk` | [SerialWalk](../lean/BinetCounts/SerialWalk.lean) | `serial_walk` |

Lean counts the full fibre of canonical root-component expressions under the recursive binet law. It proves the tree multiplicity, forest slot count, serial and parallel decomposition, word-fibre recurrence and continuation formula. The paper identifies expressions with networks and proves forest multiplicity, compression, recognition, cost and uniform generation.
