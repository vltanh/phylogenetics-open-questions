# Correspondence between the paper and Lean

The [paper](paper.tex) and [statement manifest](../lean/palomar/StarVariance/formalization.yaml) use the same theorem labels. The [Challenge](../lean/palomar/StarVariance/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/StarVariance/Solution.lean) applies the library proofs. The declaration audit records the proof dependencies used by the [reference check](../checks/check_routes.py).

| Paper result | Lean source | Targets |
| --- | --- | --- |
| Finite indicator moments (`thm:moments`) | [Moments](../lean/StarVariance/Moments.lean), [Main](../lean/StarVariance/Main.lean) | `expect_sum`, `expect_add`, `expect_smul`, `expect_const`, `expect_center_square`, `indicator_sum_mean`, `indicator_sum_second`, `finite_indicator_variance`, `finite_indicator_biased_second`, `second_moment_decomposition`, `normalized_second_moment`, `calibrated_variance` |
| Exact finite star tables (`thm:tables`) | [Main](../lean/StarVariance/Main.lean) | `overlap0_counts`, `overlap1_counts`, `overlap2_counts`, `overlap3_counts`, `history_totals`, `overlap0_law`, `overlap1_law`, `overlap2_law`, `overlap3_law`, `source_overlap2_incorrect`, `source_overlap3_incorrect`, `joint2_rows`, `joint3_rows`, `joint2_nonneg`, `joint3_nonneg` |
| Contrast-space algebra (`thm:spectrum`) | [Main](../lean/StarVariance/Main.lean) | `marginal_eigenvectors`, `overlap2_eigenvectors`, `overlap3_eigenvectors`, `contrast_geometry`, `canonical_correlations`, `overlap2_flag_factorization`, `overlap3_refresh_factorization`, `first_series_coefficient_gaps` |
| Count recurrence (`thm:counts`) | [Main](../lean/StarVariance/Main.lean) | `singleWalk_const`, `pairWalk_const`, `pairWalk_add`, `pairWalk_nonneg`, `pairWalk_marginal`, `pairWalk_product`, `independent_outliers`, `overlap2_marginal`, `overlap3_marginal`, `overlap3_refresh_step`, `pearson_symmetric`, `g_symmetric`, `three_locus_g_rule`, `three_locus_pearson_iff`, `published_g_three_locus_mean`, `published_g_three_locus_joint`, `three_locus_mean`, `three_locus_pair2`, `three_locus_pair3` |
| Finite backward-equation certificate (`thm:deme`) | [TwoDeme](../lean/StarVariance/TwoDeme.lean) | `six_leaf_orbit_sizes`, `six_leaf_balanced_pair_counts`, `six_leaf_caterpillar_pair_counts`, `two_deme_certificates`, `two_deme_coefficients`, `two_deme_polynomial`, `balanced_mass_gap`, `finite_time_witness`, `exchangeable_shape_mixture`, `star_correlation_joint`, `correlation_eigenvectors` |
| Whole-gene finite-locus refutation (`thm:finitecounter`) | [TwoDeme](../lean/StarVariance/TwoDeme.lean) | `three_locus_joint_general`, `three_locus_joint_correlation`, `three_locus_joint_gap`, `finite_outlier_variance_gap`, `finite_outlier_variance_strict`, `finite_outlier_biased_second_strict`, `published_g_variance_gap`, `six_leaf_gene_codes`, `six_leaf_gene_codes_nodup`, `star_gene_weight_total`, `deme_gene_weight_total`, `star_full_second_numerator`, `deme_full_second_numerator`, `actual_second_moment_gap`, `actual_second_moment_strict`, `all_taxa_gap_scaling`, `star_full_first_numerator`, `deme_full_first_numerator`, `actual_means_agree`, `actual_variance_gap`, `actual_variance_strict`, `all_taxa_table_variance_strict` |
| Conditional positive-series comparison (`thm:series`) | [Series](../lean/StarVariance/Series.lean) | `hermiteTerm_nonneg`, `hermiteTerm_mono`, `hermiteTerm_zero`, `hermite_series_gap`, `hermite_series_strict`, `radial_tail_certificate` |
| Continuous-time law (`thm:flow`) | [Flow](../lean/StarVariance/Flow.lean), [Witness](../lean/StarVariance/Witness.lean) | `unique_curve`, `forest_solution`, `continuous_law`, `at_log_three` |
| Last draw (`thm:scores`) | [Recursion](../lean/StarVariance/Recursion.lean) | `rank_one_step`, `score_step` |
| A lower bound from the quadratic score (`thm:energy`) | [Energy](../lean/StarVariance/Energy.lean) | `mean_le_couple`, `first_bound`, `energy_bound`, `energy_gap` |
| Symmetric rewards (`thm:contrast`) | [Contrast](../lean/StarVariance/Contrast.lean) | `radial_score`, `pearson_lower` |
| A signed tail (`thm:blocks`) | [Blocks](../lean/StarVariance/Blocks.lean) | `moments`, `tail_mass` |
| Repeated blocks (`thm:repeat`) | [Repeat](../lean/StarVariance/Repeat.lean) | `independent_blocks` |
| Uniform rejection probability (`thm:mass`) | [Mass](../lean/StarVariance/Mass.lean) | `positive_mass` |
| Uniform gap (`thm:tail`) | [Tails](../lean/StarVariance/Tails.lean) | `cutoff_interval`, `threshold_signal`, `pearson_gap`, `uniform_gap` |
| Separation of limit values (`thm:separation`) | [Witness](../lean/StarVariance/Witness.lean) | `separation`, `limiting_variance` |
| Observed variance (`thm:observed`) | [Observable](../lean/StarVariance/Observable.lean) | `measured_table`, `observed_gap` |

## Interpretation

Lean checks the continuous-time backward equations, the whole-gene example, a uniform finite Pearson variance gap, the variance identity under explicit pair laws and the comparison of any limits. The draft applies sampling consistency, the multivariate central limit theorem, Taylor expansion and continuity of binary refinements.

The structure `Experiment` records the weights, indicators, marginals, peer multiplicities and joint rejection probabilities. The theorem `measured_table` derives the variance, and `observed_gap` applies the uniform inequality. The table sequence in `limiting_variance` takes convergence as its only probabilistic hypothesis. Its proof is independent of the series certificate. The optional theorem `radial_tail_certificate` takes the Hermite representations and first coefficient as inputs. The executable checks and their complexity analysis are separate.
