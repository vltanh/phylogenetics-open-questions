# Lean and Palomar

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile pins transitive dependencies. Lean and Comparator compilation are deferred. All eight Challenge and Solution proofs remain explicit placeholders.

| Declaration | Manuscript statement |
| --- | --- |
| `intern_gives_projection` | §2, ordered interning constructs the topological quotient and the projection |
| `path_lifts` | Theorem 1, a quotient path lifts from any chosen original endpoint |
| `endpoint_scores_eq` | Theorem 1, the possible scores and thus the maxima agree at each compatible endpoint |
| `stable_partition_refines` | Theorem 1, every partition with the profile and predecessor-set properties refines the canonical partition |
| `posted_max_eq` | Theorem 2, grouping identical family lists preserves the maximum |
| `reverse_affine_scores` | §3, reversing both inputs preserves local affine scores |
| `full_match_iff_spells` | Theorem 3, full-length score is equivalent to exact path spelling |
| `binary_score_equivalence` | Theorem 3, equality of local score functions is equivalent to equality of path-word languages |

The Lean definitions use one topological vertex space for the tagged disjoint union. Interning is defined by scanning the finite keys; its faster hash-table implementation is in Python. Local alignment scores are defined from affine steps. The arithmetic bounds, the CNF reduction to the finite-language comparison, and the experimental checks remain at paper and Python level. The archive includes the same definitions, statement inventory, pins, paper and checks.
