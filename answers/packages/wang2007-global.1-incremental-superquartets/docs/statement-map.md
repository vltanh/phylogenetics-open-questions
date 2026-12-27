# Paper–Lean correspondence

Every mathematical definition is in `lean/SuperquartetCache/Defs.lean`, copied
verbatim into the independent Challenge. Real-valued weights are used.  A name marked “target” is
also restated verbatim in Challenge and Solution; helper proofs remain in the library.

| Paper statement | Lean declarations | Interpretation |
|---|---|---|
| Theorem 1, finite-sum update | `incremental_exact` (target) | Old matrix minus destroyed contributions plus born contributions equals the exact new matrix. No normalization hypothesis is needed. |
| Theorem 1, confidences and maximizing pairs | `confidence_exact` (target), `best_pairs_exact` | Exact source denominator is retained. |
| Theorem 1, complete deterministic merge trace | `greedy_trace_exact` (target) | Recursively defined full/incremental selectors return the same list of moves. |
| Lemma 2, survivor/cardinality counts | `survivors_card`, `destroyed_card`, `destroyed_pascal_count` | A legal merge removes two active IDs; destroyed quartets are the concrete set difference. |
| Lemma 2, births and freshness | `born_membership`, `born_card`, `born_not_previously_seen` (targets) | Births contain the fresh ID, are counted by three-subsets, and were absent from all past keys. |
| Theorem 3, legal stage sizes | `legal_after_card` | Starting cardinality decreases by exactly one in each legal transition. |
| Theorem 3, actual full cost | `actual_full_cost`, `full_calls_closed` (targets) | Actual quartet-set sizes along a run give `C(n+1,5)`. |
| Theorem 3, actual birth/cache cost | `actual_new_cost`, `actual_cache_cost`, `birth_calls_closed` (latter two targets) | Actual born-set sizes give `C(n,4)+C(n-1,4)`. |
| Theorem 3, death/small-memory calls | `actual_death_cost`, `actual_recompute_cost`, `death_calls_closed`, `recompute_calls_closed` (targets) | No update after size four; actual recomputation count is `2B−1`. |
| Binomial summation in Theorem 3 | `shifted_hockey` | Pascal induction, matching the paper proof. |
| Lemma 4, split construction | `disfavored_split` (target) | Any proposed pair can be avoided by one split of a quartet. |
| Lemma 4, uniform scores | `uniform_aggregate`, `uniform_normalized` (latter target) | Every candidate pair has the same baseline; uniform oracle is positive/normalized. |
| Lemma 4, admissible positive perturbation | `complement_twice`, `signal_normalized`, `change_one_normalized` (middle target) | Weights `2/3,1/6,1/6` obey complement symmetry and sum to one over splits. |
| Lemma 4, identical transcript and changed winner | `change_one_agrees`, `change_one_aggregate`, `missing_quartet_changes_decision` (last target) | Quantifies over arbitrary finite queried-key sets, including future keys. |
| Theorem 5, distinct required keys | `evolve_seen_card`, `required_keys_card` (latter target) | Accumulation is proved disjoint using global freshness, and has cardinality `B`. |
| Theorem 5, sufficient transcripts | `determined_covers`, `determined_stages_cover`, `evolve_seen_subset`, `transcript_lower_bound` (last target) | Any transcript sufficient for every scored stage has at least `B` keys. |

## Operational boundary

Theorem 3's arithmetic and memory bounds count six scatter operations per born or
destroyed quartet and scans of the active pair matrix. Lean proves the exact
combinatorial call counts and matrix invariance; it does not formalize Python's
allocator, arithmetic bit complexity or likelihood-optimizer workspace.

Theorem 5 is formalized as finite transcript sufficiency. A deterministic exact
oracle procedure run on uniform responses yields such a transcript: every oracle
with the same answers must produce the same correct full trace. This standard
interpretation is explained in the paper; no programming-language operational
semantics is part of the Lean model.

There is no formalization of a claim that arbitrary independent weight tables are
likelihood-realizable. Neither the paper nor the code claims that.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
