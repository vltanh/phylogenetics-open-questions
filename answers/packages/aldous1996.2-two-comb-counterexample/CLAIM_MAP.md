# Lean claim map

| Manuscript scope | Lean declarations and hypotheses |
| --- | --- |
| Marked word construction and proper clades in Theorem 1 | `Bicomb.tree_markedWord` reads the two arms. `Bicomb.clade_at_ends` identifies the proper nonsingleton clades of distinct-label arms by the prefix of the prescribed size from either end. |
| Restricting the induced tree in Theorem 1 | `Bicomb.restrict_comb` commutes with filtering the bottom-first sequence. `Bicomb.restrict_markedWord` commutes with filtering both arms when a label survives. `Bicomb.erase_markedWord` gives the same word-level restriction. |
| Insertion count in Theorem 1 | `Bicomb.placement_counts` counts the position sets of a group of positive size and identifies the two end sets. `Bicomb.deletion_fraction` computes their ratio with the same internal permutation factor on both sides. |
| Labelled witnesses in Theorem 1 | `Bicomb.marked_witnesses` and `Bicomb.comb_not_balanced` evaluate the exact word enumeration. `Bicomb.classical_giraffe_witnesses` verifies the PDA and Yule witness masses. |
| Discrete coefficient step in Theorem 2 | `Bicomb.coefficient_degrees` restricts distinct integral degrees satisfying the coefficient equation to one and two. |

The manuscript proves exchangeability and group elimination for the marked-order probability laws, the support equivalence, the mixture representation, the elimination integral equation, and the analytic classification. The Lean target list covers the steps in the table. [Manuscript](docs/paper.pdf) · [Comparator](lean/palomar/Bicomb/comparator.json)
