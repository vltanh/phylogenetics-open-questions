# Correspondence between the manuscript and Lean

The statements use the shared definitions in `lean/CertifiedSelection/Defs.lean`. Proofs are in `lean/CertifiedSelection/Main.lean`.

| Paper | Lean declaration | Exact content |
|---|---|---|
| Theorem 1 | `path_mass_monotone` | Finite sums of products of nonnegative coefficients are coefficientwise monotone. |
| Theorem 2(a) | `envelope_sound` | A componentwise maximum envelope dominates every descendant candidate's path sum. |
| Theorem 2(b) | `minimum_id_lower` | The index tree's minimum ID bounds every descendant ID. |
| Theorem 2(b) | `optimistic_rank_sound` | An exact candidate preceding an optimistic score/ID bound precedes every model bounded by it. |
| Theorem 2(c) | `top_k_certificate` | A selected k-set is top-k when it lies in the universe and its members precede valid bounds for every omitted model. |
| Theorem 2(d) | `search_invariant` | Every legal prefix selects an exact top set, preserves coverage and accounts for each expansion. |
| Theorem 2(d) | `search_cost` | Evaluating the root and both children per expansion takes at most 2H−1 score evaluations. |
| Theorem 3 | `normalization_cancels` | Dividing all edge weights by a common positive constant preserves the order of two consensus objective values. |
| Lemma 4 | `training_counts` | The six displayed motif multisets have precisely the stated row and query-letter counts. |
| Lemma 5 | `training_score_formulas` | Fitting those counts gives all six distinct score formulas in the table. |
| Lemma 6(a) | `root_dominates_visible` | Root beats A, B, A2 and each B leaf for every natural t. |
| Lemma 6(b) | `right_branch_preferred` | B beats A whenever t is positive. |
| Lemma 6(c) | `hidden_beats_root` | A1 beats the root when t is at least three. |
| Theorem 7 | `strict_greedy_failure` | The seven-node Hierarchical and EarlyStop score functions both return the root, which is suboptimal for t at least three. |
| Theorem 7 | `greedy_ratio` | The root/A1 score ratio equals `4 (1677/3136)^t`. |
| Lemma 8 | `replicated_branch_preferred` | The replicated A/B parent score formulas strictly prefer B for positive k,t. |
| Lemma 9 | `pair_probability_bound` | Nonnegative p,q with p+q at most one satisfy pq at most one quarter. |
| Lemma 10 | `visible_score_bound` | Under the stated row-count and pair-probability hypotheses, score is at most `80k (1/4)^t`. |
| Theorem 11 | `fixed_k_loss_bound` | When R is positive and `(16/9)^t > 4kR`, any score satisfying that upper bound is less than `hiddenScore/R`. |
| Theorem 11 | `short_threshold` | Twice the bit length of 4kR suffices for positive k,R. |
| Lemma 12 | `early_trace_subset` | Each count record in the actual recursive EarlyStop trace is in the corresponding full greedy trace. |
| Theorem 13(a) | `copies_realize` | Every positive k is the number of leaves of some binary copy shape. |
| Theorem 13(b) | `replicated_tree_failure` | For the concrete recursive family, the hidden block has exactly k leaf occurrences, all have the claimed hidden score, and every actual greedy/EarlyStop trace score is smaller by a factor greater than R. |

## Formal scope

Lean covers finite path sums, the frontier invariant at every legal emission, the evaluation bound, normalization for fixed selected models, literal motif counts, replicated greedy traces and the logarithmic sufficient length. Copies are occurrences with equal counts. The Python heap, Forward loop, timings and production pipeline are outside the formal definitions. The failure applies to ungapped profiles fitted by add-one smoothing on a prescribed training tree. The exact algorithm and synthetic benchmarks concern finite Forward sums. Ranking corrected HMMER scores and measuring end-to-end speed and alignment accuracy in WITCH-NG remain open.
