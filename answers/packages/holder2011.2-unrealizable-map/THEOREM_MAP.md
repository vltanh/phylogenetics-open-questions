# Paper–Lean correspondence

All library names below have namespace `HolderMAP`. The independent Palomar modules use the same statements and definitions in namespace `HolderMAPChallenge`; they import only Mathlib. `lean/scripts/sync_palomar.py --check` checks exact source agreement for all 21 definitions and 27 target statements. Its generated Solution includes the complete five-module proof development, so the Challenge cannot obtain any project theorem through its imports.

This is a source correspondence audit, not an elaboration or kernel check.

## Definitions

| Paper object | Lean definition | Convention |
|---|---|---|
| DNA words of length `n` | `Word n` | `Fin n → Fin 4` |
| Literal JC jump process | `wordProb` | Uniform coordinate and different letter, `3n` choices |
| Integer walk recurrence `C_j(d)` | `rawCount` | Extended polynomially in real sequence length |
| Specified-endpoint probability `P_n(j,d)` | `pairProb` | `rawCount n j d / (3n)^j`; not shell mass |
| Profiled count term `e^(−k) k^k/k!` | `profiledPoisson` | Natural exponent gives `0^0 = 1` |
| `g_t(k)` | `countWeight t k` | `t^k` times `profiledPoisson` |
| Edge mean `x` and exponential prior `ρ` | `tiltedPoisson` | `x` is expected total count |
| Prior attenuation `t` | `attenuation ρ` | `1/(1+ρ)` |
| Profiled score, Eq. (3) | `starScore` | Three pair sums; all pair distances are 2 |
| Unprofiled score, Eq. (2) | `jointScore` | Three separate nonnegative free means |
| Observed words, Eq. (1) | `dataWord` | First two positions contain `a`; remaining positions 0 |
| Exactly `k` jumps | `JCReach` | Inductive sequence of Hamming-distance-one steps |
| Feasible shared ancestor | `Realizable` | One word and three literal histories |
| Three permutations of `(0,2,2)` | `IsCorner` | Explicit disjunction |
| `F/I`, Eq. (4) | `lossRatio` | `8t(9n+2)/(9 exp(1)n²)` |

The intermediate `KernelBounds` structure is proved for the actual `pairProb` by `jc_kernel_bounds`. The principal results assume only `n ≥ 4`, `0 < t ≤ 1`, and natural counts; no abstract kernel bound or unproved tail assumption is an input to them.

## Numbered results

| Paper statement | Lean declarations | Source module / proof route |
|---|---|---|
| Theorem 1(1): unique global count maximum | `unique_global_map` | `Optimization`; exhaustive zero/positive cases, using `jc_kernel_bounds` |
| Theorem 1(2): exact second score and all equality cases | `exact_runner_up` | `Optimization`; strict bounds for positive alternatives and large corners |
| Theorem 1(3): impossible optimum | `impossible_middle` | `Realizability`; literal histories imply Hamming bounds, then two-position pigeonhole |
| Theorem 1(3): corners feasible and exactly optimal among feasible histories | `corners_realizable`, `exact_realizable_optimum` | `Realizability`; explicit two-step paths and exact runner-up result |
| Theorem 1(4): exact ratio | `exact_loss_ratio` | `Main`; substitute exact Poisson and kernel formulas |
| Theorem 1: unique unprofiled joint optimum | `joint_profile_le`, `joint_profile_attained`, `unique_joint_map` | `Main`; separate mean profiles and equality in a product of positive bounded factors |
| Corollary 2: unbounded loss, explicit `n = 4(K+1)` | `lossRatio_le_four_div_n`, `unbounded_realizability_loss` | `Main`; exact ratio and `exp(1) ≥ 5/2` |
| Corollary 2: every score above the feasible optimum is unrealizable | `every_above_runner_up_is_unrealizable` | `Main`; feasible optimum bound |
| Lemma 3: zero probabilities, exact `p₂,p₄`, positivity, all-count bounds and ratio cap | `pairProb_zero_of_lt`, `pairProb_two`, `pairProb_four`, `pairProb_nonneg`, `pairProb_le_p2`, `pairProb_le_p4`, `jc_kernel_bounds` | `JCWalk`, `Optimization` |
| Lemma 4: exact unique mean profile and monotonicity | `tilted_profile_le`, `tilted_profile_at_mean`, `tilted_profile_eq_iff`, `countWeight_antitone` | `Poisson`; exponential inequality, rescaling and consecutive-count comparison |

## Supporting identities and proof fidelity

| Paper component | Lean support |
|---|---|
| Literal process equals radial recurrence (Eq. 5) | `neighbor_sum`, `wordProb_eq_pairProb`, `pairProb_step` |
| Three actual pair distances and full-word score | `dataWord_distance`, `score_uses_literal_words` |
| Eight-step polynomial table | `raw_8_0` through `raw_8_8` |
| Positive polynomial certificates in Appendix A | `eight_count_bound_1` through `eight_count_bound_8`, `pairProb_3_le_four`, `pairProb_5_le_four`, `pairProb_6_le_four`, `pairProb_7_le_four`, `pairProb_eight_return_le_four` |
| Finite bound extended to every count | `pairProb_eight_max`, `radial_upper_step`, `radial_upper_later`, `pairProb_le_p4` |
| Eq. (11), strict alternative-score bounds | `positiveOther_over_corner`, `largeCorner_over_corner`, `positiveOther_lt_corner`, `largeCorner_lt_corner` |
| Eq. (12), corner below maximum | `corner_over_middle`, `corner_lt_middle` |
| Literal history obstruction and construction | `reach_distance_le`, `short_to_dataWord`, `no_common_radius_one`, `dataWord_two_steps` |

The paper and Lean use the same eight-step polynomial/contraction argument, the same count-case partition and the same ancestral-word obstruction. Neither relies on a finite count search. The paper's statements about the original authors, historical motivation and practical scope are documentary context, not additional mathematical theorems. No minimality in alignment length or number of taxa is asserted.
