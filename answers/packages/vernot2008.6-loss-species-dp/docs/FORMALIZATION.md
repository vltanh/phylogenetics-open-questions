# Formalization correspondence

`LossSpecies.Defs` uses finite rooted trees, labelled leaves, occupied child parts and the literal PCC recurrence. The direct source score treats strict intermediate species vertices and mapped endpoints separately. Its component minimum ranges over literal unit-cost loss histories.

| Manuscript argument | Lean declarations |
| --- | --- |
| Child occupancies characterize the mapped species node | `local_map_iff` |
| Single-family and total score decomposition | `localDecomposition`, `totalDecomposition` |
| Minimizing independently within partitions and selecting the least feasible partition | `independent_child_minima`, `partition_choice_minimum` |
| Componentwise tie criterion and product of child choices | `minimizing_children_iff`, `partition_tie_product` |
| Literal PCC recurrence attains a least cost | `literal_history_minimum` |
| Restrict capacities, normalize duplications and convert to the literal star recurrence | `restrict_capacity_history`, `normalize_capacity_history`, `capacity_star_history` |
| Complete families have zero origin penalty, and per-family bounds sum | `complete_origin_penalty`, `complete_star_aggregate` |

The optimization proofs are for the partition recurrence and product of choices. Relating arbitrary unordered topology enumeration and backtracking to those choices is a manuscript and executable result. The star conversion takes a flattened capacity history as input. The manuscript supplies the expansion from the full species-tree reconciliation into that history and the contraction of single-species subtrees to star PCC exits. The complete-family sum in Lean takes the per-family score bound explicitly. The fixed-tree compressed implementation is compared with the literal recurrence in Python.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. `palomar/LossSpecies/comparator.json` lists the exported declarations. The Solution uses `propext`, `Quot.sound`, and `Classical.choice`.
