# Paper and Lean statements

Definitions are shared verbatim
between `SparseConsensus/Defs.lean` and the independent Challenge.

| Paper | Lean declaration(s) in `SparseConsensus` | Exact scope |
|---|---|---|
| Lemma 1, endpoint optimality | `chain_weight_le_endpoint`, `endpoint_attained` | Every reverse-ordered increasing chain ending at `p` is bounded by its recursively defined rational label. A chain attains it |
| Theorem 2, rectangular optimum | `rectangle_optimal` | `IsGreatest` over all admissible finite chains |
| Theorem 3, dense equality | `sparse_dense_value` | Sparse rectangle maximum equals the explicitly defined dense recurrence |
| Theorem 4, boundary selector | `dense_first_iff_preferred`, `preferred_unique` | Recursive diagonal/up/left first-endpoint walk iff boundary selector. Uniqueness |
| Theorem 4, numeric guard bridge | `diagonal_guard`, `up_guard` | Endpoint guards equal literal dense numeric guards. Positive current score required for up guard |
| Corollary 5, full traceback | `sparse_trace_iff_dense`, `sparse_trace_unique`, `sparse_trace_exists`, `sparse_trace_optimal` | Equality of sparse/dense traceback relations. A unique feasible optimal returned list exists |
| Theorem 6(a) | `effective_dense` | Dense values with effective weights agree with the extension recurrence. |
| Theorem 6(a) | `effective_endpoint` | The recursively computed extended labels equal ordinary labels under the effective weights. |
| Theorem 6(a) | `extended_equal` | The sparse maximum in a box equals the extended dense value. |
| Theorem 6(b) | `extended_diagonal` | The numeric diagonal tie test selects the maximizing corner. |
| Theorem 6(b) | `extended_up` | At positive value, a score-preserving up move is equivalent to a maximizing endpoint in the previous rows. |
| Theorem 6(b) | `extended_trace` | The sparse relation holds exactly for the list returned by the zero-stopping numeric walk. |
| Theorem 6(b) | `extended_attains` | The returned chain is admissible and its folded score is the dense value. |
| Theorem 6(c) | `extended_optimal` | Monotone extensions give a greatest folded score over admissible chains. |
| Section 2, support bound | `support_bound` | The coverage and cardinality hypotheses imply the union bound and the product bound. |
| Theorem 7 | `trace_length` | Strict growth in both coordinates bounds the length by the smaller axis. |
| Theorem 7 | `extension_regret` | Local effective-weight errors bounded by ε entail exact-score loss of at most 2 min(I,J)ε. |

## Interpretation

Lean verifies exact rational scores and traceback, the support bound under per-alignment cardinality limits, and equivalence to the numeric dense walk for arbitrary deterministic rational extensions with a zero stop. Monotone extensions give a greatest folded score. A uniform error at evaluated cells bounds the loss against exact weights. The binary64 interpretation, array operations, complexity and pipeline measurements are outside Lean.

The library uses one-based coordinates. Returned lists begin at the last matched endpoint. The executable maps are indexed by zero-based query position, with unmatched positions marked by `-1`. The set `E` omits nonpositive weights. Compression preserves all supplied columns. An effective gain of zero on an admitted cell leaves it in `E`. In `Rounded.lean` the step takes a point and the accumulated rational score. `numericTrace` checks each individual numeric predecessor and `ExtendedTrace` uses the selected maximizers of sparse labels. The zero stop returns no further matches.
