# Lean draft

The toolchain is Lean 4.37.0-rc1 and Mathlib is pinned at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Compilation and Comparator were deferred. The Solution still contains seven explicit proof placeholders. The final guarded-step argument has an uncompiled tactic draft.

| Paper | Lean declaration in GuardedInsertionChallenge |
| --- | --- |
| Theorem 1, segment composition | jc_semigroup |
| Theorem 1, single-site conditional gain | insertion_factor |
| Theorem 1, product gain over all sites | conditional_gain |
| Theorem 1, upper bound for screening | screen_bound |
| Theorem 1, equality of screened and full ordered scans | screen_same_winner |
| Theorem 1, positive pendant floor | positive_pendant_bound |
| Proposition 2, optimum of the edge surrogate | edge_optimizer |
| Theorem 3, acceptance and augmented-data lower bounds | guarded_step |

The Lean mass argument corresponds to the four summands at an attachment point. The construction of those masses from pruning messages is at paper level. Lean's guarded step assumes the attained baseline inequality from that paper-level construction, then states all four score comparisons. The finite grid and tie rule are expressed by ordered split lists and a shared starting candidate. The paper analyzes the traversal, and the executable checks exercise it on synthetic trees.
