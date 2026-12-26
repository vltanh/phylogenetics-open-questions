# Scope of the Lean proofs

| Manuscript result | Lean coverage |
| --- | --- |
| Lemma 1, private splits | `privateCriterion` characterizes contraction-minimality by a private input split for every internal edge. `edgeBound` injects those edges into the input indices. |
| Single-split example | `oneSplit_minimal_iff` gives exactly the choices of attaching the unconstrained taxa to either side, and `oneSplit_count` proves the corresponding power of two. |
| Theorem 2, sound decoding | `accepted_edge_extends_iff` identifies the input split extensions exactly with the indicated path edges. `goodFrame_paths_nonempty` establishes that the endpoints are separated. `accepted_decode_minimal` proves that decoding an accepted frame gives a minimal split system, and `accepted_splitSide_injOn` proves that distinct frame edges give distinct full splits. |
| Theorem 2, inverse and uniqueness | The manuscript reconstructs the frame by rooting at the anchor and choosing the least private witness for each edge. |
| Theorem 3, state recurrence | `acceptedLists_iff`, `completions_card` and `frame_trace_sum` count the accepted traces exactly. Distinct first choices have disjoint sets of traces. The manuscript relates each terminal hull state to the two hull endpoints and identifies the traces with the accepted encodings. |
| Theorem 3, resource and access bounds | The manuscript proves the preprocessing, rank access, listing and sampling bounds. The Python solver implements the layered state graph with exact integer counts. |

The split-system model represents compatible full splits as a laminar family oriented away from an anchor. The split-equivalence theorem and restriction argument in Section 1 of the manuscript relate this model to phylogenetic trees.
