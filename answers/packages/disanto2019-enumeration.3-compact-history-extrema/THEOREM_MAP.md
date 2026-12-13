# Paper–Lean correspondence

All declarations below use the namespace `CompactExtrema`. Indices in the paper
are 1-based; Lean uses 0-based indices. `Shape.size = n−1` for an n-leaf tree.

| Paper | Lean | Content |
|---|---|---|
| Lemma 1 | `constraints_prefix` | Actual subtree bounds imply every postorder prefix bound. |
| Lemma 2 | `caterpillar_constraints`, `caterpillar_labels_eq` | On a chain the two labeling sets coincide. |
| Lemma 3 | `cherry_zero`, `second_cherry` | Every noncaterpillar has a non-first proper cherry. |
| Lemma 4 | `missing_prefix`, `missing_not_compact` | Explicit two-point missing Catalan labeling. |
| Theorem 1 | `compact_count_le`, `compact_count_eq_iff` | Universal Catalan upper bound, equality exactly on caterpillars. |
| Theorem 2 | `spine_size`, `spine_caterpillar`, `maximum_compact_count` | All-size maximum and its attainment. |
| Lemma 5 | `mass_inflate`, `inflate_recover`, `gapLabels_injective`, `gapLabels_forbidden` | Insertion of zero and two injects a smaller Catalan set into the complement. |
| Theorem 3 | `noncaterpillar_gap` | At least `C_(n−3)` missing labels for every noncaterpillar. |
| Lemma 6 | `broom_constraints`, `tail_catalan`, `broom_complement_image` | Exact complement and inverse deletion for the balanced-core family. |
| Theorem 4 | `broom_attains_gap`, `broom_not_caterpillar`, `maximum_noncaterpillar_count` | Sharp value and greatest noncaterpillar count at every size. |

## Credited background and boundaries

- Disanto–Rosenberg (2019), Corollary 7, identifies compact histories with these
  subtree-capacity vectors. The formalization takes that concrete representation
  as its definition; it does not re-prove the published quotient bijection.
- `catalanCount` is the cardinality of the standard prefix-composition model. The
  equivalence to Dyck paths and the binomial closed form are classical background,
  not assumed as hypotheses of the new Lean theorems.
- Leaf labels and left–right orientations do not affect the capacity count.
  `Shape` retains the binary branching structure and a postorder coordinate choice.
- No minimizing-tree theorem or uniqueness theorem for the second-largest shape
  is claimed. The Python count recurrence is a reference calculation and was not
  extracted from Lean.
- The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
