# Paper and Lean correspondence

Every numbered mathematical result uses the same definitions and proof argument as the Lean draft. All code is uncompiled. The independent interfaces expose every public supporting theorem as a separate target; they do not import the implementation library.

| Paper result | Canonical Lean declaration |
| --- | --- |
| Lemma 2: rectangular exponential majorant | `GapShapes.delannoy_le_product` |
| Theorem 1: exact literal ending-shape count | `GapShapes.card_full_mask_row_shapes` |
| Lemma 3: recent-window count | `GapShapes.anchor_window_bound` |
| Theorem 4: bounded-gap upper bound | `GapShapes.bounded_gap_states` |
| Theorem 4: sharp unary staircase examples | `GapShapes.bounded_gap_sharp` |
| Theorem 5: literal random-prefix anchor moments | `GapShapes.random_anchor_moment` |
| Existence of row-count dyadic certificates | `GapShapes.exists_dyadic_certificate` |
| Existence of geometric half-tail certificates | `GapShapes.exists_half_tail_certificate` |
| Theorem 6: all natural raw-state moments | `GapShapes.random_shape_moment` |
| Equation (5): explicit polynomial state moments | `GapShapes.random_shape_moment_polynomial` |
| Theorem 6: retained-state consequence | `GapShapes.pruned_shape_moment` |

## Full target inventory

The package has 85 independent target statements. Exact source headers are recorded in `lean/scripts/targets.json`; comparator names and metadata are generated from the same inventory.

## Boundary

The Lean model begins with original-column anchor masks and actual row groups. The lossless decoder and mask-count correspondence are proved. The character parsing and the external dynamic-program implementation are not formally refined. The exact checker independently uses literal full row masks and column merges to audit that interpretation.

The probability model is a constructed finite law of nonempty columns, with explicit product laws, suffix masks and latest occupied indices. Its row events are dependent and are not assumed independent. The dyadic and half-tail existence lemmas complete the finite certificates used for polynomial growth.
