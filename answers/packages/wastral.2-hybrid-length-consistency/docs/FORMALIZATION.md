# Formal scope

Lean covers integrated-history algebra, density and measure inequalities, the sharp weight criterion, path inequalities, channel averaging, a low-variance reversal, exchangeable noise, arbitrary contamination bounds and almost sure recovery from coordinate margins.

The paper constructs the coalescent coupling, interprets rate and observation laws, evaluates elementary integrals and identifies the density. Lean takes integrability and the stated MSC marginal identities as inputs. The terminal theorem uses an injective quartet map. The manuscript identifies the tree and algorithm guarantees that use it.

[Paper](paper.pdf) · [Challenge](../lean/palomar/HybridConsistency/Challenge.lean) · [Solution](../lean/palomar/HybridConsistency/Solution.lean) · [Comparator](../lean/palomar/HybridConsistency/comparator.json)

The table lists the library declarations. The corresponding Challenge targets have the same short names in the namespace `HybridConsistencyChallenge`.

| Paper | Lean source | Theorem |
| --- | --- | --- |
| Proposition 1 and Theorem 2. integrated Kingman histories and normalized masses | [Histories](../lean/HybridConsistency/Histories.lean) | `three_lineage_laplace` |
| Proposition 1 and Theorem 2. integrated Kingman histories and normalized masses | [Histories](../lean/HybridConsistency/Histories.lean) | `four_lineage_laplace` |
| Proposition 1 and Theorem 2. integrated Kingman histories and normalized masses | [Histories](../lean/HybridConsistency/Histories.lean) | `balanced_history_formula` |
| Proposition 1 and Theorem 2. integrated Kingman histories and normalized masses | [Histories](../lean/HybridConsistency/Histories.lean) | `caterpillar_history_formula` |
| Proposition 1 and Theorem 2. integrated Kingman histories and normalized masses | [Histories](../lean/HybridConsistency/Histories.lean) | `mass_positive` |
| Proposition 1 and Theorem 2. integrated Kingman histories and normalized masses | [Histories](../lean/HybridConsistency/Histories.lean) | `normalized_mass_formula` |
| Theorem 2. exact exponential tilt and contrast dominance | [Tilt](../lean/HybridConsistency/Tilt.lean) | `exponential_power_bound` |
| Theorem 2. exact exponential tilt and contrast dominance | [Tilt](../lean/HybridConsistency/Tilt.lean) | `tilt_odds_dominates` |
| Theorem 2. exact exponential tilt and contrast dominance | [Tilt](../lean/HybridConsistency/Tilt.lean) | `tilt_contrast_dominates` |
| Theorem 2. exact exponential tilt and contrast dominance | [Tilt](../lean/HybridConsistency/Tilt.lean) | `tilt_contrast_strict` |
| Theorem 2. exact exponential tilt and contrast dominance | [Tilt](../lean/HybridConsistency/Tilt.lean) | `contrast_from_mass` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `channel_is_probability` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `calibrated_gap_formula` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `channel_slope_nonnegative` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `gap_mono` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `hybrid_preserves_support` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `mixture_preserves_support` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `rate_mixture_preserves_support` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `score_scaling` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `mixture_gap_linear` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `hybrid_gap_formula` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `hybrid_gap_formula_second` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `actual_hybrid_preserves_support` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `affine_threshold` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `affine_zero_slope` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `exact_threshold` |
| Proposition 3, Theorem 4 and Proposition 5. calibrated gaps, mixtures and thresholds | [Channel](../lean/HybridConsistency/Channel.lean) | `zero_slope_threshold` |
| Theorem 12. exact rescue and correlated-rate reversal | [Examples](../lean/HybridConsistency/Examples.lean) | `exp_neg_nat_log_two` |
| Theorem 12. exact rescue and correlated-rate reversal | [Examples](../lean/HybridConsistency/Examples.lean) | `exact_example_parameters` |
| Theorem 12. exact rescue and correlated-rate reversal | [Examples](../lean/HybridConsistency/Examples.lean) | `strict_rescue_example` |
| Theorem 12. exact rescue and correlated-rate reversal | [Examples](../lean/HybridConsistency/Examples.lean) | `correlated_rate_reversal` |
| Proposition 14. full-quartet objective and perturbation stability | [Global](../lean/HybridConsistency/Global.lean) | `finite_assignment_optimal` |
| Proposition 14. full-quartet objective and perturbation stability | [Global](../lean/HybridConsistency/Global.lean) | `finite_tree_family_optimal` |
| Proposition 14. full-quartet objective and perturbation stability | [Global](../lean/HybridConsistency/Global.lean) | `margin_stability` |
| Proposition 6. pointwise density normalization, positivity and conditional concordance | [Density](../lean/HybridConsistency/Density.lean) | `conditional_contrast_bounds` |
| Proposition 6. pointwise density normalization, positivity and conditional concordance | [Density](../lean/HybridConsistency/Density.lean) | `conditional_contrast_antitone` |
| Proposition 6. pointwise density normalization, positivity and conditional concordance | [Density](../lean/HybridConsistency/Density.lean) | `short_length_contrast` |
| Proposition 6. pointwise density normalization, positivity and conditional concordance | [Density](../lean/HybridConsistency/Density.lean) | `density_positive` |
| Proposition 6. pointwise density normalization, positivity and conditional concordance | [Density](../lean/HybridConsistency/Density.lean) | `density_normalization` |
| Proposition 6. pointwise density normalization, positivity and conditional concordance | [Density](../lean/HybridConsistency/Density.lean) | `density_calibrated_gap` |
| Theorem 7. actual probability-integral association, general weights and support preservation | [Weighting](../lean/HybridConsistency/Weighting.lean) | `associated_integral_bound` |
| Theorem 7. actual probability-integral association, general weights and support preservation | [Weighting](../lean/HybridConsistency/Weighting.lean) | `antitone_integral_bound` |
| Theorem 7. actual probability-integral association, general weights and support preservation | [Weighting](../lean/HybridConsistency/Weighting.lean) | `antitone_margin_preservation` |
| Theorem 7. actual probability-integral association, general weights and support preservation | [Weighting](../lean/HybridConsistency/Weighting.lean) | `monotone_weight_contrast` |
| Theorem 7. actual probability-integral association, general weights and support preservation | [Weighting](../lean/HybridConsistency/Weighting.lean) | `arbitrary_weight_contrast_floor` |
| Theorem 7. actual probability-integral association, general weights and support preservation | [Weighting](../lean/HybridConsistency/Weighting.lean) | `short_cutoff_contrast_one` |
| Theorem 7. actual probability-integral association, general weights and support preservation | [Weighting](../lean/HybridConsistency/Weighting.lean) | `affine_weighted_integral` |
| Theorems 7 and 9. actual weighted-margin preservation with explicit MSC mean premise | [Weighting](../lean/HybridConsistency/Weighting.lean) | `monotone_length_preserves_support` |
| Theorem 9. monotone estimated-length kernels | [Weighting](../lean/HybridConsistency/Weighting.lean) | `estimated_length_kernel_antitone` |
| Theorem 8. sharp universal calibrated-reset weight criterion and explicit reversal | [WeightRegion](../lean/HybridConsistency/WeightRegion.lean) | `threshold_quality_realizes` |
| Theorem 8. sharp universal calibrated-reset weight criterion and explicit reversal | [WeightRegion](../lean/HybridConsistency/WeightRegion.lean) | `lower_contrast_reset_reversal` |
| Theorem 8. sharp universal calibrated-reset weight criterion and explicit reversal | [WeightRegion](../lean/HybridConsistency/WeightRegion.lean) | `reset_preservation_iff` |
| Theorem 8. sharp universal calibrated-reset weight criterion and explicit reversal | [WeightRegion](../lean/HybridConsistency/WeightRegion.lean) | `general_contrast_mixture_preservation` |
| Lemma 10. Single success and root waiting times | [Fields](../lean/HybridConsistency/Fields.lean) | `balanced_path_order` |
| Lemma 10. First merger below the last species divergence | [Fields](../lean/HybridConsistency/Fields.lean) | `caterpillar_path_order` |
| Lemma 10. Mean weight comparison | [Fields](../lean/HybridConsistency/Fields.lean) | `ordered_weight_means` |
| Theorem 11. Normalized masses | [Fields](../lean/HybridConsistency/Fields.lean) | `coupled_contrast` |
| Theorem 11. Integrated channel margins | [Fields](../lean/HybridConsistency/Fields.lean) | `general_channel_margin` |
| Theorem 15. Adversarial class | [Fields](../lean/HybridConsistency/Fields.lean) | `robust_observation_gap` |
| Theorem 15. Equal reset contributions | [Fields](../lean/HybridConsistency/Fields.lean) | `exchangeable_reset` |
| Theorem 15. Eventual optimality almost surely | [Fields](../lean/HybridConsistency/Fields.lean) | `coordinate_strong_law` |
| Theorem 13. Rate moments and strict support gap | [Fields](../lean/HybridConsistency/Fields.lean) | `rate_calibration` |
| Theorem 13. Hybrid reversal | [Fields](../lean/HybridConsistency/Fields.lean) | `weighted_rate_reversal` |
| Theorem 13. Calibrated score formulas | [Fields](../lean/HybridConsistency/Fields.lean) | `rate_gap_formulas` |
| Theorem 11. Variable rate margin | [Fields](../lean/HybridConsistency/Fields.lean) | `variable_rate_margin` |
| Theorem 15. Whole-tree relabeling and contamination | [Fields](../lean/HybridConsistency/Fields.lean) | `coherent_observation_gap` |
| Lemma 10. Both cherries successful | [Fields](../lean/HybridConsistency/Fields.lean) | `balanced_double_order` |
