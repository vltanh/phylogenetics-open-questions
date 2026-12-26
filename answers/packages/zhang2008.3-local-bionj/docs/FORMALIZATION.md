# Formalization correspondence

`LocalBioNJ.Defs` models weighted compatible splits, representative restrictions, symmetric row minima, and the BioNJ distance and variance reductions. The targets use real arithmetic. The separate executable uses rational tables.

| Manuscript argument | Lean target |
| --- | --- |
| Split contributions to the NJ score | `split_score` |
| Finite descent to a reciprocal pair | `reciprocal_basin` |
| Strict row preference for a cherry against a leaf separated by an internal cut | `true_cherry_row_of_cut` |
| First-step counting bound from protected reciprocal cherries, with no bad start when at most one start is unprotected | `protected_starts_bound` |
| Six-leaf caterpillar with the middle reciprocal noncherry | `six_leaf_false_basin` |
| Quartet certification with a supplied uniform error bound | `quartet_guard_certificate` |
| Soundness of the zero-margin guard below half the shortest internal edge | `quartet_guard_exact_sound` |
| Exact classification when every original quartet is resolved by a split | `quartet_guard_of_resolved` |
| BioNJ variance quadratic and its minimizer on the unit interval | `bioWeight_minimizes` |

The strict preference theorem takes a separating cut as a witness. The counting theorem takes the protected starts, and the guard completeness theorem takes quartet resolution as an explicit property. The manuscript supplies the binary-tree witnesses, the arbitrary-size sharp caterpillar construction, the topology argument for repeated joins, probability recursion and runtime bounds. The exact recursive outcome laws and repeated guard updates are checked in Python.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. `palomar/LocalBioNJ/comparator.json` lists the audited declarations. The Solution uses `propext`, `Quot.sound`, and `Classical.choice`.
