# Statement and proof correspondence

Lean verifies the finite-law consistency criterion under witness and dominance hypotheses, averaging for independent daughters, the split test, convolution and edge differential identities, ranked histories, restricted scores, coupling bounds given event estimates, adverse ratios and quartet inequalities. The manuscript supplies the branching law, general tree arguments, witnesses and event probabilities. The interval score comparisons use a separate Python checker.

## From the process to the finite law

The species tree is rooted, has no stem and starts with a single gene. The target and candidate scores are unrooted. Each `Observation` projects the candidate splits to the observed species. Intersecting their image with the informative gene split set removes trivial images and counts any surviving split once. Label indices follow alphabetical order with the outgroup last. The `Five` namespace uses the ingroup $a,b,c,d$ with outgroup $g$.

The finite observation space for `Law` can record the observed species and informative splits. The paper derives the witness and root-division hypotheses for exact optimization. `Available` is the score comparison implied by admitting a witnessed tree. `rootDominance` takes the pointwise split bounds and independence of the daughters as inputs. `consistencyCriterion` uses domination only for candidates whose mean is at least the true mean. Their dominating witness must have a nonzero second moment of the score difference. The strict improvement for trees missing the root split ensures the dominating tree differs from the truth. The finite proof uses centered moments, including for ties. `positive_score_transfer` is the pathwise implication for the separate strong law argument in Theorem 1.

## Sparse observations

`Slice` records an ideal score, the partial-coverage contribution, split hits, excess sample counts and a coupling failure. These statistics have finite range even though the number of surviving copies is unbounded. `SparseLaw` requires the event identities and bounds proved in the paper. The leading masses combine the geometric point probability and the probability of distinct marks. The hits can overlap. The tail costs at most one and a failed coupling costs at most two.

Use scale one on the comparison law, including when multiplying by a coverage indicator. For `fiveGap` condition first on survival of the outgroup and use the unrestricted or complete-ingroup score. For `sevenGap` include disagreement caused by the outgroup in the error term, using its uniform upper bound. For `completeGap` condition first on outgroup survival and multiply by the ingroup coverage indicator. The paper divides by the common positive acceptance probability when it passes to the retained sample. `Principal` uses separate bounds on the errors in accepted and joint adverse masses. Its limit parameter is the branch-length scale, distinct from the sample size.

## Split probabilities and quartets

`GeneTree.splits` tests disjoint label sets on opposite sides of a cut in the copy tree. `split_test_inclusion` sums over forbidden labels. `state_convolution` treats independent finite inputs. The paper applies the finite table to the state distribution of a branching process. `mixed_integral_derivative` and `flow_initial` verify the solution of the mixed differential equation. The backward equation, uniqueness argument, change of variables and logarithmic evaluation are in Section 7.

`quartet_mixture` and `quartet_term` give the clock comparison for the conditional probabilities in Section 8. `offclock_positions` bounds the placement sum before the exceptional shared position is subtracted. `offclock_retention` and `offclock_lower` control the resulting numerical estimate. The assignment of placements to tree events and the ranked distribution are manuscript arguments. [The interval checker](../checks/scores.py) computes the table and the quartet comparison in Section 10.

## Declaration index

| Paper | Library declaration | Comparator target in `FastMulRFSCriticalChallenge` |
|---|---|---|
| Section 5 | [`quartet_gate_adverse_limit`](../lean/FastMulRFSCritical/Adverse.lean) | `quartet_gate_adverse_limit` |
| Section 5 | [`complete_gate_adverse_limit`](../lean/FastMulRFSCritical/Adverse.lean) | `complete_gate_adverse_limit` |
| Section 5 | [`adverse_ratio_error`](../lean/FastMulRFSCritical/Adverse.lean) | `adverse_ratio_error` |
| Section 5 | [`adverse_ratio_relative`](../lean/FastMulRFSCritical/Adverse.lean) | `adverse_ratio_relative` |
| Section 5 | [`adverse_ratio_tendsto`](../lean/FastMulRFSCritical/Adverse.lean) | `adverse_ratio_tendsto` |
| Section 5 | [`expanded_gate_adverse_bound`](../lean/FastMulRFSCritical/Adverse.lean) | `expanded_gate_adverse_bound` |
| Section 5 | [`expanded_survival_bounds`](../lean/FastMulRFSCritical/Adverse.lean) | `expanded_survival_bounds` |
| Section 5 | [`expanded_mass_bounds`](../lean/FastMulRFSCritical/Adverse.lean) | `expanded_mass_bounds` |
| Section 7 | [`state_count`](../lean/FastMulRFSCritical/Automaton.lean) | `state_count` |
| Section 7 | [`state_merge`](../lean/FastMulRFSCritical/Automaton.lean) | `state_merge` |
| Section 7 | [`state_allowed`](../lean/FastMulRFSCritical/Automaton.lean) | `state_allowed` |
| Section 7 | [`state_pure`](../lean/FastMulRFSCritical/Automaton.lean) | `state_pure` |
| Section 7 | [`state_clade`](../lean/FastMulRFSCritical/Automaton.lean) | `state_clade` |
| Section 7 | [`split_test_exact`](../lean/FastMulRFSCritical/Automaton.lean) | `split_test_exact` |
| Section 7 | [`state_forbidden`](../lean/FastMulRFSCritical/Automaton.lean) | `state_forbidden` |
| Section 7 | [`split_test_inclusion`](../lean/FastMulRFSCritical/Automaton.lean) | `split_test_inclusion` |
| Section 6 | [`consistencyCriterion`](../lean/FastMulRFSCritical/Classification.lean) | `consistencyCriterion` |
| Section 6 | [`dominanceExclusion`](../lean/FastMulRFSCritical/Classification.lean) | `dominanceExclusion` |
| Section 7 | [`state_mass_total`](../lean/FastMulRFSCritical/Convolution.lean) | `state_mass_total` |
| Section 7 | [`state_convolution`](../lean/FastMulRFSCritical/Convolution.lean) | `state_convolution` |
| Section 7 | [`convolution_empty`](../lean/FastMulRFSCritical/Convolution.lean) | `convolution_empty` |
| Section 7 | [`convolution_pure`](../lean/FastMulRFSCritical/Convolution.lean) | `convolution_pure` |
| Section 7 | [`convolution_flag`](../lean/FastMulRFSCritical/Convolution.lean) | `convolution_flag` |
| Section 7 | [`convolution_both`](../lean/FastMulRFSCritical/Convolution.lean) | `convolution_both` |
| Section 7 | [`accepted_flags`](../lean/FastMulRFSCritical/Convolution.lean) | `accepted_flags` |
| Section 7 | [`split_mass_inclusion`](../lean/FastMulRFSCritical/Convolution.lean) | `split_mass_inclusion` |
| Section 6 | [`strictConsistency`](../lean/FastMulRFSCritical/Criterion.lean) | `strictConsistency` |
| Section 6 | [`tieObstruction`](../lean/FastMulRFSCritical/Criterion.lean) | `tieObstruction` |
| Section 6 | [`rootDominance`](../lean/FastMulRFSCritical/Daughters.lean) | `rootDominance` |
| Section 6 | [`reversalBound`](../lean/FastMulRFSCritical/Deviations.lean) | `reversalBound` |
| Section 6 | [`exclusionBound`](../lean/FastMulRFSCritical/Deviations.lean) | `exclusionBound` |
| Section 6 | [`exclusion`](../lean/FastMulRFSCritical/Deviations.lean) | `exclusion` |
| Sections 4 and 5 | [`ungated_score_lower`](../lean/FastMulRFSCritical/Drift.lean) | `ungated_score_lower` |
| Sections 4 and 5 | [`complete_score_lower`](../lean/FastMulRFSCritical/Drift.lean) | `complete_score_lower` |
| Sections 4 and 5 | [`expanded_score_lower`](../lean/FastMulRFSCritical/Drift.lean) | `expanded_score_lower` |
| Section 8 | [`Five.candidate_split_sets`](../lean/FastMulRFSCritical/Five.lean) | `five_candidate_split_sets` |
| Section 8 | [`Five.candidate_one_split`](../lean/FastMulRFSCritical/Five.lean) | `five_candidate_one_split` |
| Section 8 | [`Five.score_difference_bounds`](../lean/FastMulRFSCritical/Five.lean) | `five_score_difference_bounds` |
| Section 8 | [`Five.without_outgroup`](../lean/FastMulRFSCritical/Five.lean) | `five_without_outgroup` |
| Section 8 | [`Five.partial_split_histograms`](../lean/FastMulRFSCritical/Five.lean) | `five_partial_split_histograms` |
| Section 8 | [`Five.partial_permutation`](../lean/FastMulRFSCritical/Five.lean) | `five_partial_permutation` |
| Section 8 | [`Five.yule_four_counts`](../lean/FastMulRFSCritical/Five.lean) | `five_yule_four_counts` |
| Section 8 | [`Five.signal`](../lean/FastMulRFSCritical/Five.lean) | `five_signal` |
| Section 8 | [`Five.size_bounds`](../lean/FastMulRFSCritical/FiveDrift.lean) | `five_size_bounds` |
| Section 8 | [`Five.score_lower`](../lean/FastMulRFSCritical/FiveDrift.lean) | `five_score_lower` |
| Section 8 | [`Five.expanded_mass_bound`](../lean/FastMulRFSCritical/FiveDrift.lean) | `five_expanded_mass_bound` |
| Section 8 | [`Five.expanded_gate_bound`](../lean/FastMulRFSCritical/FiveDrift.lean) | `five_expanded_gate_bound` |
| Section 7 | [`flow_time_derivative`](../lean/FastMulRFSCritical/Flow.lean) | `flow_time_derivative` |
| Section 7 | [`flow_time_nonneg`](../lean/FastMulRFSCritical/Flow.lean) | `flow_time_nonneg` |
| Section 7 | [`flow_pgf_derivative`](../lean/FastMulRFSCritical/Flow.lean) | `flow_pgf_derivative` |
| Section 7 | [`flow_jac_derivative`](../lean/FastMulRFSCritical/Flow.lean) | `flow_jac_derivative` |
| Section 7 | [`flow_side_formula`](../lean/FastMulRFSCritical/Flow.lean) | `flow_side_formula` |
| Section 7 | [`flow_primitive_derivative`](../lean/FastMulRFSCritical/Flow.lean) | `flow_primitive_derivative` |
| Section 7 | [`mixed_flow_derivative`](../lean/FastMulRFSCritical/Flow.lean) | `mixed_flow_derivative` |
| Section 7 | [`mixed_integral_derivative`](../lean/FastMulRFSCritical/Flow.lean) | `mixed_integral_derivative` |
| Section 7 | [`flow_initial`](../lean/FastMulRFSCritical/Flow.lean) | `flow_initial` |
| Section 6 | [`fluctuations`](../lean/FastMulRFSCritical/Fluctuation.lean) | `fluctuations` |
| Sections 4, 5 and 8 | [`sparseBound`](../lean/FastMulRFSCritical/Gaps.lean) | `sparseBound` |
| Sections 4, 5 and 8 | [`fiveGap`](../lean/FastMulRFSCritical/Gaps.lean) | `fiveGap` |
| Sections 4, 5 and 8 | [`sevenGap`](../lean/FastMulRFSCritical/Gaps.lean) | `sevenGap` |
| Sections 4, 5 and 8 | [`completeGap`](../lean/FastMulRFSCritical/Gaps.lean) | `completeGap` |
| Section 6 | [`secondMoment`](../lean/FastMulRFSCritical/Moments.lean) | `secondMoment` |
| Section 6 | [`fourthMoment`](../lean/FastMulRFSCritical/Moments.lean) | `fourthMoment` |
| Section 9 | [`offclock_positions`](../lean/FastMulRFSCritical/Offclock.lean) | `offclock_positions` |
| Section 9 | [`offclock_retention`](../lean/FastMulRFSCritical/Offclock.lean) | `offclock_retention` |
| Section 9 | [`offclock_lower`](../lean/FastMulRFSCritical/Offclock.lean) | `offclock_lower` |
| Section 5 | [`quartet_mass_control`](../lean/FastMulRFSCritical/Principal.lean) | `quartet_mass_control` |
| Section 5 | [`complete_mass_control`](../lean/FastMulRFSCritical/Principal.lean) | `complete_mass_control` |
| Section 5 | [`quartet_gate_error`](../lean/FastMulRFSCritical/Principal.lean) | `quartet_gate_error` |
| Section 5 | [`quartet_gate_limit_from_errors`](../lean/FastMulRFSCritical/Principal.lean) | `quartet_gate_limit_from_errors` |
| Section 5 | [`complete_gate_error`](../lean/FastMulRFSCritical/Principal.lean) | `complete_gate_error` |
| Section 5 | [`complete_gate_limit_from_errors`](../lean/FastMulRFSCritical/Principal.lean) | `complete_gate_limit_from_errors` |
| Section 8 | [`quartet_mixture`](../lean/FastMulRFSCritical/Quartet.lean) | `quartet_mixture` |
| Section 8 | [`quartet_term`](../lean/FastMulRFSCritical/Quartet.lean) | `quartet_term` |
| Sections 2 and 4 | [`candidate_split_sets`](../lean/FastMulRFSCritical/Ranked.lean) | `candidate_split_sets` |
| Sections 2 and 4 | [`candidate_one_split`](../lean/FastMulRFSCritical/Ranked.lean) | `candidate_one_split` |
| Sections 2 and 4 | [`score_difference_bounds`](../lean/FastMulRFSCritical/Ranked.lean) | `score_difference_bounds` |
| Sections 2 and 4 | [`partial_split_histograms`](../lean/FastMulRFSCritical/Ranked.lean) | `partial_split_histograms` |
| Sections 2 and 4 | [`yule_six_counts`](../lean/FastMulRFSCritical/Ranked.lean) | `yule_six_counts` |
| Sections 2 and 4 | [`complete_counts`](../lean/FastMulRFSCritical/Ranked.lean) | `complete_counts` |
| Sections 2 and 4 | [`yule_six_probabilities`](../lean/FastMulRFSCritical/Ranked.lean) | `yule_six_probabilities` |
| Sections 2 and 4 | [`six_distinct_signal`](../lean/FastMulRFSCritical/Ranked.lean) | `six_distinct_signal` |
| Sections 2 and 3 | [`critical_thinning`](../lean/FastMulRFSCritical/Thinning.lean) | `critical_thinning` |
| Sections 2 and 3 | [`complete_multiplet_bound`](../lean/FastMulRFSCritical/Thinning.lean) | `complete_multiplet_bound` |
| Sections 2 and 3 | [`complete_multiplet_series`](../lean/FastMulRFSCritical/Thinning.lean) | `complete_multiplet_series` |
| Sections 2 and 3 | [`positive_score_transfer`](../lean/FastMulRFSCritical/Thinning.lean) | `positive_score_transfer` |
