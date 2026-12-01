# Paper-to-Lean statement map

All Lean files are uncompiled proof drafts. This table describes intended exact
statement correspondence, not kernel acceptance. Definitions are shared verbatim
between `SparseConsensus/Defs.lean` and the independent Challenge.

| Paper | Lean declaration(s) in `SparseConsensus` | Exact scope |
|---|---|---|
| Lemma 1, endpoint optimality | `chain_weight_le_endpoint`, `endpoint_attained` | Every reverse-ordered increasing chain ending at `p` is bounded by its recursively defined rational label; a chain attains it |
| Theorem 2, rectangular optimum | `rectangle_optimal` | `IsGreatest` over all admissible finite chains |
| Theorem 3, dense equality | `sparse_dense_value` | Sparse rectangle maximum equals the explicitly defined dense recurrence |
| Theorem 4, boundary selector | `dense_first_iff_preferred`, `preferred_unique` | Recursive diagonal/up/left first-endpoint walk iff boundary selector; uniqueness |
| Theorem 4, numeric guard bridge | `diagonal_guard`, `up_guard` | Endpoint guards equal literal dense numeric guards; positive current score required for up guard |
| Corollary 5, full traceback | `sparse_trace_iff_dense`, `sparse_trace_unique`, `sparse_trace_exists`, `sparse_trace_optimal` | Equality of sparse/dense traceback relations; unique feasible optimal returned list exists |

Supporting lemmas prove maxima attain their values, Bellman labels are attained,
rectangle monotonicity and recurrence, selector preservation under each move,
and first-endpoint existence. `consensus_correct` also derives the dense optimum
directly from Theorems 2 and 3.

## Representation choices

- Points use positive one-based coordinates in Lean. Python and Rust use zero-based
  input coordinates and compressed positive indices internally.
- Lean stores matched-pair lists in reverse order so their last endpoint is the
  head. This matches the direction of traceback; the Python mapping is indexed
  by original query position.
- Rational weight results apply to arbitrary finite supports. For upstream
  semantics, `E` contains only the positive supplied cells, while coordinate
  compression retains all supplied keys, including zero keys.
- The theorem compares mathematical recurrence and trace specifications. It does
  not claim formal refinement of Python/Rust arrays, the Fenwick loops, binary64
  arithmetic, HMM score construction, or asymptotic/bit complexity.

The unnumbered source audit, support-size observation, standard data-structure
invariant, and operation-count discussion remain paper/source arguments. Every
numbered mathematical result has the matching declarations above.
