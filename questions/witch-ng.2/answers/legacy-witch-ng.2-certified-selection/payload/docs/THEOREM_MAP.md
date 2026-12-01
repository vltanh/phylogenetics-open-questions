# Paper–Lean correspondence

All numbered mathematical statements in `paper.tex` map to the following 20 public declarations in `lean/CertifiedSelection/Main.lean`. The Palomar challenge repeats their definitions and signatures in an independent module. The wording below states the actual formal scope; it does not promote a conditional certificate into a verified implementation.

| Paper | Lean declaration | Exact content |
| --- | --- | --- |
| Theorem 1 | `path_mass_monotone` | Finite sums of products of nonnegative coefficients are coefficientwise monotone. |
| Theorem 2(a) | `envelope_sound` | A componentwise maximum envelope dominates every descendant candidate's path sum. |
| Theorem 2(b) | `minimum_id_lower` | The index tree's minimum ID bounds every descendant ID. |
| Theorem 2(b) | `optimistic_rank_sound` | An exact candidate preceding an optimistic score/ID bound precedes every model bounded by it. |
| Theorem 2(c) | `top_k_certificate` | A selected k-set is top-k when it lies in the universe and its members precede valid bounds for every omitted model. |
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
| Theorem 11 | `fixed_k_loss_bound` | For positive k,R and t at least 6kR, **any score satisfying that upper bound** is less than `hiddenScore/R`. |
| Lemma 12 | `early_trace_subset` | Each count record in the actual recursive EarlyStop trace is in the corresponding full greedy trace. |
| Theorem 13(a) | `copies_realize` | Every positive k is the number of leaves of some binary copy shape. |
| Theorem 13(b) | `replicated_tree_failure` | For the concrete recursive family, the hidden block has exactly k leaf occurrences, all have the claimed hidden score, and every actual greedy/EarlyStop trace score is smaller by a factor greater than R. |

## The concrete bridge in Theorem 13

Theorem 11 alone is a scalar implication. Theorem 13 supplies its hypotheses from a recursively defined training tree. Its private supporting proofs establish aggregate counts, preference for the B child, balanced query-letter counts for every visited node, the bound on every visited model's training size, and the score of each hidden leaf occurrence. Thus the final result does not assume the desired visitation property.

Each occurrence in the hidden list represents a separate fitted leaf model. Equal count vectors are deliberately allowed. Row identities and model IDs for this replication are not individually encoded in Lean; the paper realizes occurrences by disjoint copies of the literal twenty-row multisets. The score computation depends only on the formalized counts.

## Boundaries of the formalization

- The best-first queue invariant is explained in the paper and checked against exhaustive Python rankings. Lean proves the mathematical certificate and envelope bounds, not a refinement theorem for Python's heap or Forward loop.
- The normalization result is an exact real-arithmetic statement. It does not claim bit-for-bit agreement between differently ordered floating-point calculations.
- HMMER's final sequence bit score, default `hmmbuild` training, sequence/tree inference, and biological accuracy are outside the definitions.
- Reported operation counts and timings are executable observations, not Lean theorems.
- No Lean compilation was run. The package contains complete draft proof terms and static checks, but no claim of kernel acceptance.
