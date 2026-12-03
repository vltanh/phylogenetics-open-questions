# Draft Lean scope

| Draft declaration | Manuscript claim |
| --- | --- |
| `corridor_iff` | Lemma 1, coordinate characterization via earliest and latest endpoints |
| `last_residue_mode` | Section 3, exact pair mode from last row residue times |
| `alignment_path_equivalence` | Theorem 2, paths expand to alignments and witnesses compress to paths |
| `layer_state_bound` | Theorem 2, finite layer and bound on reachable states |
| `pair_bound_consistent` | Theorem 3, consistency on every legal transition |
| `pair_bound_admissible` | Theorem 3, bound against any completion |
| `pair_bound_dominates` | Theorem 3, dominance over the unrestricted pairwise bound |
| `reduced_edge_nonnegative` | Theorem 3, nonnegative reduced weights for A-star |

The definitions spell out rowwise Hamming membership, designated bands,
ordered ranks, terminal paths and rational induced-pair affine costs.
The proof of the indexed-heap complexity and the explicit bound on
pair table cells remain in the manuscript. The executable prototype
uses integer match, mismatch, opening and extension costs. Each draft
target includes an explicit unfinished proof. Lean compilation and
Comparator evaluation were deferred.
