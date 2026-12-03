# Formal scope

| Paper | Lean target |
| --- | --- |
| Lemma 1 | branch_retained |
| Section 2, pruning and observations | restriction_observation |
| Theorem 2 | nelp_detected_by_pairs |
| Corollary 3 | mixed_reduces_to_two |
| Theorem 4 | rectangular_rigidity |
| Corollary 5 | tree_side_distinguishes |
| Theorem 6 | integer_witness |

The Lean code represents the active vertices of a rooted DAG as a finite subset and permits finitely many positive real lengths on each arc. It encodes a displayed rooted weighted tree by its root-to-leaf depths and common prefix depths. The positive branch lengths make these coordinates a complete invariant of displayed rooted leaf-labelled trees after suppression. Pair reduction retains the root and uses the two original labels in order. Its single suppression rule merges parallel arcs immediately. The integer bound is represented by squaring the integer length and comparing it with the integer power of the total number of length values.

All seven Lean proofs are placeholders. Elaboration, kernel checking and Comparator were deferred. Python separately checks exact display equality through restriction and the NELP statements on finite examples.
