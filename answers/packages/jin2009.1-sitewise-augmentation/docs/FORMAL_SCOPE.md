# Draft Lean scope

| Manuscript claim | Lean target |
| --- | --- |
| Lemma 1, induced connectivity from one-change site explanations | score_one_projection |
| Theorem 2, projection from any augmentation under the padding bound | cover_from_augmentation |
| Theorem 2, time-compatible solution from every vertex cover | augmentation_from_cover |
| Theorem 2, decision equivalence and exact optimum | decision_reduction and transfer_optimum |
| Corollary 3, quantitative approximation bounds | transfer_approximation_bounds |

Sorted endpoint pairs encode simple undirected graph edges. A switching is an explicit arc set assigning a parent to every non-root vertex. The ambient topological rank rules out cycles, so the switching has one rooted component. The site score threshold uses one switching and extended binary labelling per site. This avoids formalizing a numeric minimum over switchings while stating an equivalent decision predicate.

The six principal claims are stated. All six library proofs and their Challenge counterparts are unfinished. Solution points to the same library declarations. The manuscript gives polynomial certificate verification, counts the size of the reduction and invokes the established complexity of Vertex Cover. The Lean draft specifies the mathematical decision equivalence and approximation bounds. Formal encoding of complexity classes and of the polynomial reductions is outside this draft.
