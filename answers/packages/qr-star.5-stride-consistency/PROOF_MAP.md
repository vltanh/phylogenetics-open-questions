# Proofs and model assumptions

Lean verifies the STRIDE lossless genealogy and root certificate, error and moment bounds, the QR comparisons, geometric estimates, normalization and strong laws under the stated hypotheses. The continuous-time construction, conditional Yule topology, DISCO restriction property, tree projections, central limit application and correspondence to software are manuscript arguments.

| Paper | Library declaration in `StrideConsistency` | Meaning and hypotheses |
|---|---|---|
| Lemma 1 | `noLoss_detected_clade` | A call in an actual recursively constructed lossless genealogy is a true clade. Valid species tree and literal `NoLoss` history are required. |
| Lemma 1, list form | `noLoss_sound_calls` | Every element of a list of actual detector calls is a proper true clade. |
| Lemma 2 | `isolated_duplication_strong` | Exact copies of a nonsingleton root-child subtree pass the minimum-block, frontier-occupancy, and first-split tests. |
| Theorem 3 | `root_certificate_edges_iff` | For proper true-clade calls, unique zero-score rooting among actual edge blocks is equivalent to observing each nonsingleton root-child block. |
| Lemma 4 | `robust_batch` | A deterministic good-call score margin larger than the bad-call true-score budget guarantees a strict comparison. |
| Lemma 5(a) | `detector_count_bound` | Any finite subset of literal vertex/pair/block call keys has cardinality at most `12nN`. |
| Lemma 5(b) | `TimedTree.length_le_time_mul_tips` | A finite timed binary tree with nonnegative lengths and height at most `H` has total duration at most `H × tips`. |
| Lemma 6 | `total_count_second_moment` | Square integrability and per-coordinate second-moment bounds imply the pooled `n²q` bound. Coordinates need not be independent. |
| Lemma 7(a) | `poisson_weighted_error` | The exponential inequality bounds the count-weighted conditional loss probability pointwise. |
| Lemma 7(b) | `integrated_loss_budget` | Given the stated integrability, sign, duration and moment hypotheses, integrates `CN(1−exp(−ρB))` and bounds it by `CρHQ`. |
| Lemma 8(a) | `pointwise_score_gap` | Lossless soundness, a witness call split by the wrong root, and a true-score budget give the actual signed-score inequality. |
| Lemma 8(b) | `positive_loss_expected_gap` | Integrable signed gap, witness and error variables with explicit pointwise and expectation hypotheses give the scalar expected margin. |
| Theorem 9(a) | `loss_radius_pos` | Positivity of the explicit loss radius for positive `n,b,Λ,H`. |
| Theorem 9(b) | `explicit_margin_lower_bound` | The radius inequality gives the displayed positive scalar margin. Positivity is also derived in `explicit_margin_pos`. |
| Theorem 10 | `all_roots_error_bound` | Square-integrable, pairwise-independent family gaps with bounded means and variances satisfy the finite-candidate Chebyshev/union bound. |
| Theorem 11 | `iid_scores_eventually_unique` | Integrable, pairwise-independent, identically distributed actual score gaps with positive means yield almost-sure eventual strict score comparisons. |
| Lemma 12 | `qr_table_true` | True profiles are constant within classes and weakly decrease along the arrows. |
| Lemma 12 | `qr_table_wrong` | Every wrong singleton rooting has an excess of at least five units in the table scaled by 90. |
| Lemma 12 | `qr_table_size` | The directed list contains at most 225 pairs. |
| Lemma 12 | `qr_profile_total` | Each ideal vector has mass 90 in integer units. |
| Lemma 13 | `qr_forced_cherry` | Only the displayed within-class and incoming arrow terms survive under forced-cherry support. Relabeling covers the other balanced root. |
| Lemma 14 | `qr_caterpillar_rival` | For a rival caterpillar only the incoming comparisons with coordinate 2 contribute. |
| Lemma 14 | `qr_strict_failure` | For unequal discordant counts the better pendant beats the reference cost with either invariant convention. |
| Lemma 14 | `qr_rival_sum` | The ordered absolute-difference weights give strict improvement in the average of the pendant costs. |
| Lemma 15 | `qr_upper` | A fitting root costs at most 900 times the coordinate error. |
| Lemma 15 | `qr_nonnegative` | Each local cost is nonnegative. |
| Lemma 15 | `qr_lower` | One violated comparison gives the lower bound for a wrong singleton root. |
| Lemma 16 | `qr_rising` | The geometric expectation of the rising factorial is the benchmark. |
| Lemma 16 | `qr_falling` | The falling factorial of the number of extra copies gives the lower benchmark. |
| Lemma 16 | `qr_raw_upper` | Rising factorials dominate raw moments. |
| Lemma 16 | `qr_clean_lower` | Bernoulli’s inequality and the next rising moment bound the clean-event series from below. |
| Lemma 17 | `qr_envelope` | Each raw coordinate lies within the gap between the benchmark and clean mass. |
| Lemma 17 | `qr_product` | Relative losses add in a lower bound for independent sides. |
| Lemma 17 | `qr_normalized` | Division by the coordinate sum is continuous at a nonzero sum. |
| Lemma 18 | `qr_separation` | The upper bound over the entire sample is less than the cost of a single witness for each competitor. |
| Lemma 14 | `qr_beaten` | A strict inequality for the sum of rival totals implies a better rival. |
| Lemma 17 | `qr_rescale` | The normalized clean mass controls the coordinate error after division by hit totals. |
| Lemma 18 | `qr_rate_gap` | The rate inequality makes the comparison strict. |
| Theorem 19 | `qr_eventual_unique` | The empirical costs eventually favor the true candidate almost surely for continuous transformations with the profile and witness bounds. |

## STRIDE

`NoLoss` builds a literal genealogy by tips, speciations and duplications. `Detected` carries the outside species set along each edge. Before any ancestral duplication it is the complement of the current clade. A duplication supplies a complete copy so that the outside set becomes the whole species set. `PairCall` permits all minimum blocks and `StrongPairCall` imposes occupancy and the local split test. The witness checks these stronger conditions. A pendant edge can be represented by its complementary block.

The continuous-time model supplies the isolated-birth density, Poisson thinning identity and the Yule law. At zero loss the coupling has no loss marks. The detector comparison uses [STRIDE](https://github.com/davidemms/STRIDE/tree/4bc570b3a1efffe96215eab185ef89b4271c375c) and the original graph checker in `checks/verify.py`. The numerical bound uses a balanced tree on four species with edge durations 1/2 and duplication rate 0.1.

## Quintet Rooting

Lean indexes the ADR table from zero. The shapes in `qrClasses` have codes 0 for caterpillar, 1 for balanced and 2 for pseudo-caterpillar. `qrUnits` uses the labels a through e in order for singleton profiles, 5 for the forced de cherry with exchangeable abc and 6 for the uniform profile. `qrPairs` includes both orientations inside each class. For the ordered absolute-difference convention use twice the reciprocal class size on those directed hinges. Arrow weights use the lower class in the printed formula and the upper class in [the program](https://github.com/ytabatabaee/Quintet-Rooting/tree/70882c495e9f72b1464a050583518527e879cd7b). In the forced-cherry lemma `i,j` are the possible discordant entries after canonical relabeling. `qr_rival_sum` uses ordered differences.

The application identifies each induced rooting with a coordinate permutation, projects neighboring edges, and derives the clean profile by conditioning on Yule tips. [DISCO](https://github.com/JSdoubleL/DISCO/tree/e22ded463331fa3c9dac01ed9416fce9755045b5) tags by overlap and cuts subtrees in postorder. The argument uses leaf disjointness and preservation of single-copy trees. `qr_eventual_unique` takes counts indexed by root, quintet and canonical coordinate. Its expectation input is the integral of each coordinate. The transformation is identity for pooled scores or division by the hit mass for within-quintet scores. The prescribed witnesses all have one singleton and four labels spanning the other side. The strong law applies to independent families even when multiple trees come from one family. The central limit argument for failure and the coupling for continuity of rates are outside the Lean statements.

## Correspondence checks

`checks/quintets.py` generates ranked histories and relabelings and checks the score using exact rational arithmetic. The optional replay compares the canonical coordinates to the stored topology permutations and calls the pinned scoring function on the clean and forced-cherry profiles. The DISCO replay tests distinct and repeated species labels and verifies the retained leaf sets and unrooted splits. It uses unrooted input with no stem on the Newick root. TreeSwift can attach a synthetic `ROOT` tip when a rooted input carries a stem length. The verification concerns the exact mathematical rules. It does not certify parsers, floating-point arithmetic or error handling.
