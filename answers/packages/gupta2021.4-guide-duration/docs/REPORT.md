# Statement and proof correspondence

Lean proves the score and missing-case inequalities and the sharp null probability for independent bounded contrasts. In the finite block model Lean relates the weighted score to modal choices, computes sum-of-pairs risk, and proves sharp mixture bounds, finite reversals and the refresh criterion for convergence. The paper identifies the emitted paths with the supported choices and explains the published scores and the software objectives.

| Paper | Library | Declaration |
|---|---|---|
| Section 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `benchmark_boundary` |
| Section 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `benchmark_rounding_certificates` |
| Lemma 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `weighted_decoder_block_score` |
| Lemma 1 | [Pairs](../lean/GuideDuration/Pairs.lean) | `sp_loss_eq_block_disagreements` |
| Theorem 2 | [Pairs](../lean/GuideDuration/Pairs.lean) | `comparison_formula` |
| Theorem 4 | [Pairs](../lean/GuideDuration/Pairs.lean) | `refresh_reversible` |
| Theorem 3 | [Modal](../lean/GuideDuration/Modal.lean) | `modal_bounds` |
| Theorem 4 | [Mean](../lean/GuideDuration/Mean.lean) | `residual_lower` |
| Theorem 3 | [Sharp](../lean/GuideDuration/Sharp.lean) | `sharp_envelope` |
| Theorem 3 | [Attain](../lean/GuideDuration/Attain.lean) | `envelope_attained` |
| Theorem 2 | [Risk](../lean/GuideDuration/Risk.lean) | `realized_difference` |
| Theorem 4 | [Risk](../lean/GuideDuration/Risk.lean) | `contrast_expansion` |
| Theorem 4 | [Risk](../lean/GuideDuration/Risk.lean) | `history_envelope` |
| Theorem 4 | [Reversal](../lean/GuideDuration/Reversal.lean) | `sign_zones` |
| Theorem 4 | [Reversal](../lean/GuideDuration/Reversal.lean) | `every_sample_length` |
| Theorem 4 | [Reversal](../lean/GuideDuration/Reversal.lean) | `opposite_finite_run_orderings` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `score_interval` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `robust_guide` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `robust_joint` |
| Section 1 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `balanced_cases` |
| Section 2 | [Sensitivity](../lean/GuideDuration/Sensitivity.lean) | `decoder_scores` |
| Proposition 1 | [Reports](../lean/GuideDuration/Reports.lean) | `record_probability_bound` |
| Proposition 1 | [Reports](../lean/GuideDuration/Reports.lean) | `record_probability_attained` |
| Proposition 1 | [Reports](../lean/GuideDuration/Reports.lean) | `record_endpoints` |
| Proposition 1 | [Reports](../lean/GuideDuration/Reports.lean) | `rejection_lower_bound` |
| Lemma 1 | [Decoding](../lean/GuideDuration/Decoding.lean) | `score_optimal_iff` |
| Lemma 1 | [Decoding](../lean/GuideDuration/Decoding.lean) | `score_decoder_iff` |
| Theorem 2 | [Decoding](../lean/GuideDuration/Decoding.lean) | `mean_choice_law` |
| Theorem 2 | [Decoding](../lean/GuideDuration/Decoding.lean) | `mixed_comparison` |
| Theorem 5 | [Moments](../lean/GuideDuration/Moments.lean) | `retained_second_moment` |
| Theorem 5 | [Lower](../lean/GuideDuration/Lower.lean) | `modal_regret_lower` |
| Theorem 5 | [Upper](../lean/GuideDuration/Upper.lean) | `modal_regret_upper` |
| Theorem 5 | [Regret](../lean/GuideDuration/Regret.lean) | `best_risk_difference` |
| Theorem 5 | [Regret](../lean/GuideDuration/Regret.lean) | `regret_bounds` |
| Theorem 5 | [Regret](../lean/GuideDuration/Regret.lean) | `example_moment_bound` |
| Theorem 5 | [Regret](../lean/GuideDuration/Regret.lean) | `finite_win` |
| Theorem 5 | [Limit](../lean/GuideDuration/Limit.lean) | `risk_limit_iff` |

## Measurements and assumptions

The paired differences in [Gupta et al., Table 1](https://doi.org/10.1093/bioinformatics/btab555) enter as rational constants. `Sensitivity` uses a bounded mean for unobserved cases and a separate rounding allowance. In Proposition 1 the null hypothesis concerns equally weighted condition means. `Reports` represents independence by the product of the band masses. It constructs extremal finite laws and bounds the false positive probability of any rule with a given minimum rejection probability on the reported bands. The closed bands at radius $0.001$ allow the full paired rounding error. The bound at radius zero treats the displayed differences literally.

## Decisions and risk

`Pairs` encodes common and block-specific residue pairs. Section 2 identifies the supported block choices with paths in the emitted graph. Given this support, `score_optimal_iff` proves that maximizing the total weighted score is equivalent to choosing a mode in every block. `score_decoder_iff` connects that statement to integer counts for each nonempty retained sample. `Sensitivity` covers the score comparisons for the other objectives. The logarithm interpretation of products and floating-point behavior lie outside the exact model.

`mean_choice_law` computes the distribution of a choice in a uniformly selected block. `mixed_comparison` substitutes it into the expected loss difference for arbitrary mixtures of predictions. The inner sum in `realizedRisk` weights the truth by the same posterior law for every prediction, encoding conditional independence of truth and sampler.

## Visits and refreshes

`Modal` uses integer counts. `Sharp` and `Attain` bound the contrast using normalized frequencies and construct extremal rational mixtures. The witnesses prescribe no transition law. `Paths` sums over the last transition and computes each marginal. `Mean` averages the retained marginals. `Risk` applies the mixture bound to each block, and `Reversal` proves both risk orderings for every positive retained length.

For Theorem 5, `Lower` bounds the probability of staying at the starting label throughout the retained window. `Moments` proves the second moment identity by extending histories one step. `Upper` applies it to centered differences of label counts. `Regret` averages the bounds across blocks. `Limit` casts the rational risks to real numbers, bounds the holding probability from below by an exponential and proves the equivalence for arbitrary sequences of burn-ins, rates and modal rules. The necessity direction requires strictly positive posterior mass on the starting label.
