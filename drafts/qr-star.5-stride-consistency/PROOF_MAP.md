# Paper-to-Lean correspondence

The sixteen targets below use the same canonical definitions and exact theorem headers in the library, independent Challenge, and Solution. `lean/scripts/sync_interfaces.py --check` checks this correspondence byte for byte. All proof terms are **source-reviewed drafts; Lean has not been run**.

The paper's numbered statements are the finite combinatorial and analytic results below. Its unnumbered continuous-time GDL specialization supplies the explicitly stated process-law inputs. This separation records the precise formal boundary; it does not assume consistency or a perfect duplication detector.

| Paper | Library declaration in `StrideConsistency` | Meaning and hypotheses |
|---|---|---|
| Lemma 1 | `noLoss_detected_clade` | A call in an actual recursively constructed lossless genealogy is a true clade. Valid species tree and literal `NoLoss` history are required. |
| Lemma 1, list form | `noLoss_sound_calls` | Every element of a list of actual detector calls is a proper true clade. |
| Lemma 2 | `isolated_duplication_strong` | Exact copies of a nonsingleton root-child subtree pass the minimum-block, frontier-occupancy, and first-split tests. |
| Theorem 3 | `root_certificate_edges_iff` | For proper true-clade calls, unique zero-score rooting among actual edge blocks is equivalent to observing each nonsingleton root-child block. |
| Lemma 4 | `robust_batch` | A deterministic good-call score margin larger than the bad-call true-score budget guarantees a strict comparison. |
| Lemma 5(a) | `detector_count_bound` | Any finite subset of literal vertex/pair/block call keys has cardinality at most `12nN`. |
| Lemma 5(b) | `TimedTree.length_le_time_mul_tips` | A finite timed binary tree with nonnegative lengths and height at most `H` has total duration at most `H × tips`. |
| Lemma 6 | `total_count_second_moment` | Square integrability and per-coordinate second-moment bounds imply the pooled `n²q` bound; coordinates need not be independent. |
| Lemma 7(a) | `poisson_weighted_error` | The exponential inequality bounds the count-weighted conditional loss probability pointwise. |
| Lemma 7(b) | `integrated_loss_budget` | Given the stated integrability, sign, duration and moment hypotheses, integrates `CN(1−exp(−ρB))` and bounds it by `CρHQ`. |
| Lemma 8(a) | `pointwise_score_gap` | Lossless soundness, a witness call split by the wrong root, and a true-score budget give the actual signed-score inequality. |
| Lemma 8(b) | `positive_loss_expected_gap` | Integrable signed gap, witness and error variables with explicit pointwise and expectation hypotheses give the scalar expected margin. |
| Theorem 9(a) | `loss_radius_pos` | Positivity of the explicit loss radius for positive `n,b,Λ,H`. |
| Theorem 9(b) | `explicit_margin_lower_bound` | The radius inequality gives the displayed positive scalar margin. Positivity is also derived in `explicit_margin_pos`. |
| Theorem 10 | `all_roots_error_bound` | Square-integrable, pairwise-independent family gaps with bounded means and variances satisfy the finite-candidate Chebyshev/union bound. |
| Theorem 11 | `iid_scores_eventually_unique` | Integrable, pairwise-independent, identically distributed actual score gaps with positive means yield almost-sure eventual strict score comparisons. |

The Challenge/Solution declarations have namespace `StrideConsistencyChallenge`, with the same final declaration names. The target registry is `lean/scripts/targets.json`; it is also used to generate the Comparator target list and axiom-audit file.

## The genealogy is explicit

`NoLoss` has three constructors: a tip, a species split, and duplication into two histories of the same species subtree. `Detected` traverses the resulting gene tree and carries the taxon set of the parent-side component. The central induction proves that this outside set is the current clade's complement until an ancestral duplication, and the entire species set afterwards. Thus soundness is derived from the gene history, not supplied as a perfect-oracle assumption.

The necessary call test `PairCall` allows all cardinality-minimum containing blocks. `StrongPairCall` adds the actual local occupancy and first-split conditions used by STRIDE on a binary tree. The witness proves this stronger test for literal duplicated copies. The universal soundness result only needs the necessary test, so the stricter tests cannot introduce erroneous lossless calls.

`blocks` includes the full and empty sets for convenience. `PairCall` requires nonempty observed components and excludes the full set. These conventions add no proper root-informative calls. The two complementary blocks of an edge have the same conflict score. The necessity direction of Theorem 3 constructs an alternative grandchild edge and verifies its block membership explicitly.

## Explicit background and application boundary

The following are mathematically described and checked against the source, but are not themselves formalized as a continuous-time process or verified program:

- The implementation correspondence from `SupportedHierachies`, `LocalCheck_clades`, `ParsimonyRoot`, and `GetRoot` at upstream commit `4bc570b3a1efffe96215eab185ef89b4271c375c` to the detector and score definitions. An independent graph checker compares finite outputs with the original routine.
- Construction of the full lossless birth genealogy, independent rate-`ρ` Poisson marks, and thinning to edge-specific losses.
- The conditional identity `E[CN 1_F] = E[CN(1−exp(−ρB))]`. Lemma 7(b) states the analytic bound on the right-hand expression, exactly as its Lean target does.
- The one-species Yule law and its second moment `2 exp(2a)−exp(a)`, the exposure bound `a ≤ ΛH`, and the isolated-birth event-density formula. The paper gives the derivations; these are unnumbered process inputs to the formal analytic lemmas.
- The application supplies standard measurability/integrability facts, derives `|D_R| ≤ CN`, and consequently bounds variance by `C²Q`. It instantiates the finite candidate type with the `2n−4` wrong edges of a binary unrooted species tree.

The numbered transfer theorems state all their mathematical hypotheses. The paper verifies those hypotheses in the stated model; no assertion of STRIDE consistency is imported as an axiom. Constructing the full GDL probability space in Lean and formally verifying the Python implementation are additional projects.

## Source review

The parent agent reviewed the genealogy, root certificate, and actual GDL argument. An independent agent reviewed `Probability.lean`, the continuous-time model, event density, weighted-loss estimate, finite-sample bound, and strong law. Their requested changes were incorporated: explicit actual-edge necessity, a corrected subset inclusion in the necessity proof, and separation of the process identities from numbered analytic claims. The source scan found no proof admissions or custom axioms outside the intentionally open Challenge.
