# Lean scope

| Manuscript claim | Lean interface |
| --- | --- |
| Nonconstant sites have positive score | `site_positive` |
| Lemma 1, projection from a one-change switching | `score_one_projection` |
| Theorem 2, cover and cardinality bound from a padded augmentation | `cover_from_augmentation` |
| Theorem 2, temporal augmentation from a cover | `augmentation_from_cover` |
| Theorem 2, decision equivalence and exact transfer optimum | `decision_reduction`, `transfer_optimum` |
| Corollary 3, quantitative approximation bounds | `transfer_approximation_bounds` |

Sorted pairs encode graph edges. A switching has one entering arc per non-root vertex and ambient rank rules out cycles. The score predicate quantifies over one switching and a binary state extension per site. Lean uses a direct rank induction to trace true vertices back to the child of the unique changing arc. The backwards direction constructs the entering arcs for the pair and triple sites explicitly.

The manuscript proves polynomial encoding and certificate checking and invokes the complexity of Vertex Cover. The general complexity classes, external hardness theorems, and the equivalence of the forbidden-cycle and integer-time descriptions are manuscript scope.

In the `lean` directory, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](../lean/palomar/TemporalAugmentation/comparator.json) uses the pinned toolchain and Mathlib in the package.
