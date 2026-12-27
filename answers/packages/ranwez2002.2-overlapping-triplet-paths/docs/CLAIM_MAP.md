# Paper and Lean statements

| Paper result | Draft declaration in `PathTripletChallenge` | Scope |
| --- | --- | --- |
| Proposition 1 | `path_identity` | Finite spine segments, two zero endpoint hairs, and the same signed sum of adjacent and skip-one pair distances. |
| Proposition 2 | `limbs_invert`, `classes_invert`, `interior_triplet_mle` | Pair-distance inversion, empirical relative-sign class frequencies and the strict-limb optimizer. The Lean likelihood comparison uses positive-probability class laws. The paper's positive empirical frequencies give zero likelihood to any candidate missing a class. |
| Theorem 3, Taylor bound | `log_remainder` | Deterministic one-pair remainder bound for the negative logarithm, on the same range of correlations. |
| Theorem 4, divergence and rearrangement | `binary_gap_kl`, `gap_rearrangement` | The binary gap divergence bound and the final algebraic sample inequality after the testing lower bound. |

The manuscript supplies the CFN tree-to-sign law, the five-class independence and Hoeffding argument, and the gap augmentation, data-processing, tensorization and testing steps. Those probabilistic arguments and the executable code are outside the Lean targets. Six library proofs are unfinished, the limb inversion has an uncompiled arithmetic proof, and Challenge contains seven placeholders. Lean, Comparator and NanoDa were deferred.
