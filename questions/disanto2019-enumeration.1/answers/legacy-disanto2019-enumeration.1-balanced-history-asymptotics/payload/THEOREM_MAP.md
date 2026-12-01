# Paper ↔ Lean correspondence

Library namespace: `BalancedHistory`. Challenge/Solution namespace: `BalancedHistoryChallenge`. `checks/targets.json` stores the exact headers, and `checks/check_package.py` compares every target across the library, Challenge and Solution.

| Paper | Declaration | Module |
|---|---|---|
| Lemma 3.1, lower power sum | `power_sum_lower` | `Arithmetic` |
| Lemma 3.1, shifted upper power sum | `power_sum_upper` | `Upper` |
| Lemma 3.2, general hook lower bound | `hook_heap_lower` | `Heaps` |
| Lemma 3.2, height-sensitive hook upper bound | `perfect_hook_heap_upper` | `Upper` |
| Lemma 3.2, perfect-tree hook recursion | `perfect_hook_succ` | `Sandwich` |
| Lemma 3.3, uniqueness of ancestral edge at a depth | `eq_of_above_of_depth_eq` | `Depth` |
| Lemma 3.3, history-to-heap count bound | `history_le_heap` | `Upper` |
| Lemma 3.4, heap cut bound | `heap_cut_upper` | `Upper` |
| Lemma 3.5, actual history injection | `forest_history_embedding` | `Lower` |
| Lemma 3.5, induced count bound | `forest_heap_le_history` | `Lower` |
| Theorem 2.1, lower side | `balanced_history_lower` | `Sandwich` |
| Theorem 2.1, upper side | `balanced_history_upper` | `Sandwich` |
| Theorem 2.1, full finite sandwich | `balanced_history_sandwich` | `Sandwich` |

The proof of Lemma 3.3's injection is `historyHeap_injective`; the count target invokes it. Definitions are concrete: recursive tree internal nodes, inclusive ancestry, a subtype of actual maps satisfying both history axioms, bounded recursive heaps, perfect trees, ancestor depth and forest heaps.

`Depth` constructs actual ancestor-at-depth edges and proves their depth, ancestry and uniqueness. `Lower` patches independent bottom heaps, recovers labels from image depths, and proves the exact product cardinality. `Upper` encodes actual histories injectively before enlarging the image set by discarding constraints; equal depths on different branches are never identified as edges.

The paper's convergent series, normalized-log error, nth-root limit and generating-function radius are proved analytic consequences of the stronger finite sandwich. They are not separate Lean real-analysis targets. The numerical extended-history recursion is cited background used for independent checks, not the formal definition of the history count.
