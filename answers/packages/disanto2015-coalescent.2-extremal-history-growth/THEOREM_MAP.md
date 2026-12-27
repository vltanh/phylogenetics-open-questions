# Paper ↔ Lean correspondence

All library declarations below are in namespace `HistoryGrowth`. The corresponding Challenge and Solution declarations have the identical statement in namespace `HistoryGrowthChallenge`. `checks/targets.json` records the exact headers; static packaging checks compare them.

| Paper statement | Library declaration | Module |
|---|---|---|
| Lemma 3.1, finite power-sum lower bound | `power_sum_lower` | `Arithmetic.lean` |
| Lemma 3.2, `K^m ≤ P(T) W_T(K)` | `hook_heap_lower` | `Heaps.lean` |
| Lemma 3.3, balanced tree at every positive order | `exists_balanced` | `Balanced.lean` |
| Lemma 3.3, `n(T) P(T) ≤ 4^m(T)` | `balanced_hook_upper` | `Balanced.lean` |
| Lemma 3.4, actual map injection | `heap_history_embedding` | `Embedding.lean` |
| Lemma 3.4, induced count inequality | `heap_le_history_stem` | `Embedding.lean` |
| Theorem 2.1, every balanced core and every stem size | `balanced_stem_lower` | `Balanced.lean` |
| Theorem 2.1, existence at every pair of sizes | `finite_construction` | `Balanced.lean` |
| Theorem 2.2, all-order finite lower certificate | `uniform_large_exponent` | `Growth.lean` |
| Theorem 2.2, universal map-count upper bound | `uniform_upper` | `Growth.lean` |
| Theorem 2.2, conjunction of both bounds | `leading_exponent_certificate` | `Growth.lean` |

## Definitions and supporting arguments

- `Defs.lean`: recursive full binary trees, their actual internal node types, inclusive ancestry, the subtype of ordinary history maps, cardinalities, recursively bounded heap labelings, hook products, balancedness, stem trees, embedded core nodes, spine edges and stem/core decomposition.
- `Trees.lean`: `leaves = nodes + 1`, finite node count, positive history count, all-map upper bound, stem sizes, ancestor decomposition and injectivity/order of spine edges.
- `Arithmetic.lean`: difference-of-powers inequality and the balanced child-size inequality `(a+b)(a+b−1) ≤ 4ab`.
- `Heaps.lean`: heap-cardinality recurrence, bounds/monotonicity/injectivity of the recovered labels, and the induction for the hook estimate.
- `Embedding.lean`: concrete map, two history axioms, recovery of labels, and the separate one-leaf-core case.
- `Growth.lean`: exact integer power/cancellation transfer and floor-division exponent arithmetic. No asymptotic premise is assumed.

The paper's displayed limit and second-order lower scale interpret the explicit finite statements; they are not additional analytic Lean targets. The finite theorem is stronger than a bare limit claim because it supplies a threshold and an `n`-leaf witness at every order beyond it. No unsupported extremal-shape characterization appears in either version.
