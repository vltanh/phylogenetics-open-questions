# Statement and proof correspondence

Lean verifies the quartet probabilities and marginals, posterior odds, reversal and regret, block covariance, fitness generator and transition law, pair-error identities and standard-error formula. The manuscript specifies how the simulation implements these models. The executable checks cover BAli-Phy outputs, empirical estimates and decoding paths. The Lean proof does not certify MCMC convergence or external software.

| Paper | Library | Declaration |
|---|---|---|
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `baseline_pos` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `mixed_pos` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `constant_interaction_pos` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `kernel_normalized` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `kernel_stationary` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `emission_singleton` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `baseline_singleton` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `mixed_singleton` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `emission_marginal` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `emission_normalized` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `baseline_marginal` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `mixed_marginal` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `baseline_normalized` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `mixed_normalized` |
| Section 2 and Theorem 1 | [Positive](../lean/HeterotachyAlignment/Positive.lean) | `singleton_normalized` |
| Theorem 1 | [Parity](../lean/HeterotachyAlignment/Parity.lean) | `proper_marginals` |
| Theorem 1 | [Parity](../lean/HeterotachyAlignment/Parity.lean) | `full_interaction` |
| Theorem 2 | [Odds](../lean/HeterotachyAlignment/Odds.lean) | `fixed_alternatives` |
| Theorem 2 | [Odds](../lean/HeterotachyAlignment/Odds.lean) | `odds_multiplier` |
| Theorem 2 | [Odds](../lean/HeterotachyAlignment/Odds.lean) | `constant_posterior_order` |
| Section 3 | [Odds](../lean/HeterotachyAlignment/Odds.lean) | `column_product` |
| Theorem 3 and Section 3 | [Risk](../lean/HeterotachyAlignment/Risk.lean) | `weighted_regret` |
| Theorem 3 and Section 3 | [Risk](../lean/HeterotachyAlignment/Risk.lean) | `weighted_regret_lower` |
| Theorem 3 and Section 3 | [Risk](../lean/HeterotachyAlignment/Risk.lean) | `decoding_reversal_and_loss` |
| Theorem 3 and Section 3 | [Risk](../lean/HeterotachyAlignment/Risk.lean) | `midpoint_loss` |
| Section 3 | [Decision](../lean/HeterotachyAlignment/Decision.lean) | `decision_threshold` |
| Section 3 | [Decision](../lean/HeterotachyAlignment/Decision.lean) | `pair_weight_prefers_full` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_rates` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_zero_limit` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_frequency` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_balance` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_decay` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_row_formula` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_row_sum` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_row_nonneg` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_stochastic` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_row_composition` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_semigroup` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_identity` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_generator` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_stationary` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_mean_rate` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_mean_positive` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_generator_balance` |
| Section 4.2 | [Profile](../lean/HeterotachyAlignment/Profile.lean) | `profile_neutral` |
| Section 4.3 | [Metrics](../lean/HeterotachyAlignment/Metrics.lean) | `pair_error_range` |
| Section 4.3 | [Metrics](../lean/HeterotachyAlignment/Metrics.lean) | `paired_error` |
| Section 4.3 | [Metrics](../lean/HeterotachyAlignment/Metrics.lean) | `paired_sample_bound` |
| Section 4.3 | [Metrics](../lean/HeterotachyAlignment/Metrics.lean) | `paired_se` |
| Section 4.1 | [Block](../lean/HeterotachyAlignment/Block.lean) | `sister_match` |
| Section 4.1 | [Block](../lean/HeterotachyAlignment/Block.lean) | `block_covariance` |

## Probability model

`QuartetModel` assumes positive frequencies summing to one, an interior internal-edge fidelity and positive pendant perturbations with both endpoints in the open unit interval. Lean indexes leaves from zero. A subset emission is a marginal sum over completions. Normalization holds algebraically and probabilistic use requires nonnegative masses. `proper_marginals` and `full_interaction` use a masked product in which a missing factor contributes one, with zero perturbation.

`AlignmentPrior` allows positive mass only for partitions and requires positive mass on the full column and its complement. `fixed_alternatives` equates the respective marginal likelihood contributions from the complement. `column_product` uses independence of columns given an alignment, which excludes sharing signs across a block. `weighted_regret` is exact for the full disagreement set. `weighted_regret_lower` allows a subset. `decision_threshold` uses a general weight for singleton and full columns. `pair_weight_prefers_full` explains why the binary reversal is specific to the score.

## Experiment

`sister_match` gives a conditional probability for two leaves with a common parent. `block_covariance` computes its variance over the signs. Conditional independence between sites gives the covariance interpretation in the paper. `profileTransition` uses unscaled time. The simulator substitutes the branch length divided by the equilibrium mean rate in the normalized treatments. `profile_generator` takes the derivative at time zero. `profile_neutral` identifies the uniform equal-input law.

`paired_error` separates changes in pair recovery and precision. `paired_sample_bound` bounds the absolute difference of paired means. `paired_se` proves the finite sum identity for the reported standard error. The experiment uses floating-point arithmetic, integer pair counts and independent simulation seeds. Interval coverage and the interpretation of Monte Carlo variability are outside these identities.
