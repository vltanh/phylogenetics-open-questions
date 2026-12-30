# Proof map

The labels refer to the [manuscript](paper.tex). The [proof dependencies](paper_routes.tsv) list the results cited by each proof.

## Exact reversible-model reconstruction of population size and speciation times

For normalized reversible substitutions and a common population parameter, Lean proves pair integration and whitening, the unknown-generator inverse at unequal ages, the spectral and F81 inverses and the finite outgroup error bound. The paper uses sampling consistency, tree reconstruction and the passage to total variation. The MAPCL fit and the forced-coalescence model remain open.

A lineage-count chain checks the unfinished mass. Pair quadrature and triple pruning over every cherry test the inverses, the star boundary and the binary exception.

[Challenge](../lean/palomar/ReversibleTimes/Challenge.lean) · [Solution](../lean/palomar/ReversibleTimes/Solution.lean) · [Comparator](../lean/palomar/ReversibleTimes/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| prop:pair | [`ReversibleTimesChallenge.exponential_tail`](../lean/palomar/ReversibleTimes/Solution.lean#L147) |
| prop:pair | [`ReversibleTimesChallenge.exponential_finite`](../lean/palomar/ReversibleTimes/Solution.lean#L151) |
| prop:pair | [`ReversibleTimesChallenge.tail_transform`](../lean/palomar/ReversibleTimes/Solution.lean#L164) |
| prop:pair | [`ReversibleTimesChallenge.finite_transform`](../lean/palomar/ReversibleTimes/Solution.lean#L175) |
| prop:pair | [`ReversibleTimesChallenge.pair_history_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L187) |
| lem:triple | [`ReversibleTimesChallenge.triple_history_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L195) |
| thm:modes | [`ReversibleTimesChallenge.pair_mode_pos`](../lean/palomar/ReversibleTimes/Solution.lean#L227) |
| thm:modes | [`ReversibleTimesChallenge.log_pair_mode`](../lean/palomar/ReversibleTimes/Solution.lean#L232) |
| thm:modes | [`ReversibleTimesChallenge.recover_time`](../lean/palomar/ReversibleTimes/Solution.lean#L236) |
| thm:modes | [`ReversibleTimesChallenge.population_bracket`](../lean/palomar/ReversibleTimes/Solution.lean#L242) |
| thm:modes | [`ReversibleTimesChallenge.contrast_from_modes`](../lean/palomar/ReversibleTimes/Solution.lean#L254) |
| thm:modes | [`ReversibleTimesChallenge.contrast_hasDeriv`](../lean/palomar/ReversibleTimes/Solution.lean#L264) |
| thm:modes | [`ReversibleTimesChallenge.contrast_strictMono`](../lean/palomar/ReversibleTimes/Solution.lean#L279) |
| thm:modes | [`ReversibleTimesChallenge.two_modes_identify`](../lean/palomar/ReversibleTimes/Solution.lean#L291) |
| thm:fibre | [`ReversibleTimesChallenge.one_mode_fibre`](../lean/palomar/ReversibleTimes/Solution.lean#L305) |
| thm:fibre | [`ReversibleTimesChallenge.one_mode_shift`](../lean/palomar/ReversibleTimes/Solution.lean#L324) |
| thm:fibre | [`ReversibleTimesChallenge.one_mode_age_differences`](../lean/palomar/ReversibleTimes/Solution.lean#L330) |
| thm:fibre | [`ReversibleTimesChallenge.positive_shift_iff`](../lean/palomar/ReversibleTimes/Solution.lean#L338) |
| thm:fibre | [`ReversibleTimesChallenge.rate_scale_invariance`](../lean/palomar/ReversibleTimes/Solution.lean#L344) |
| prop:pair | [`ReversibleTimesChallenge.integrated_pair_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L351) |
| thm:unknown | [`ReversibleTimesChallenge.log_pair_operator`](../lean/palomar/ReversibleTimes/Solution.lean#L361) |
| thm:unknown | [`ReversibleTimesChallenge.log_pair_difference`](../lean/palomar/ReversibleTimes/Solution.lean#L381) |
| thm:unknown | [`ReversibleTimesChallenge.weighted_rate_smul`](../lean/palomar/ReversibleTimes/Solution.lean#L396) |
| thm:unknown | [`ReversibleTimesChallenge.recover_generator_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L410) |
| thm:unknown | [`ReversibleTimesChallenge.unequal_age_operators`](../lean/palomar/ReversibleTimes/Solution.lean#L419) |
| thm:unknown | [`ReversibleTimesChallenge.unknown_generator_identified`](../lean/palomar/ReversibleTimes/Solution.lean#L432) |
| thm:modes | [`ReversibleTimesChallenge.operator_modes_equal`](../lean/palomar/ReversibleTimes/Solution.lean#L450) |
| thm:fibre | [`ReversibleTimesChallenge.one_rate_operators_iff`](../lean/palomar/ReversibleTimes/Solution.lean#L459) |
| thm:modes | [`ReversibleTimesChallenge.known_generator_parameters_identified`](../lean/palomar/ReversibleTimes/Solution.lean#L474) |
| thm:unknown | [`ReversibleTimesChallenge.unknown_parameters_identified`](../lean/palomar/ReversibleTimes/Solution.lean#L483) |
| prop:pair | [`ReversibleTimesChallenge.gene_pair_semigroup`](../lean/palomar/ReversibleTimes/Solution.lean#L501) |
| prop:pair | [`ReversibleTimesChallenge.gene_pair_marginal`](../lean/palomar/ReversibleTimes/Solution.lean#L514) |
| prop:pair | [`ReversibleTimesChallenge.symmetrize_inverse`](../lean/palomar/ReversibleTimes/Solution.lean#L524) |
| prop:pair | [`ReversibleTimesChallenge.symmetrize_diagonal`](../lean/palomar/ReversibleTimes/Solution.lean#L531) |
| prop:pair | [`ReversibleTimesChallenge.normalized_rate_preserved`](../lean/palomar/ReversibleTimes/Solution.lean#L537) |
| prop:pair | [`ReversibleTimesChallenge.cfc_entry`](../lean/palomar/ReversibleTimes/Solution.lean#L543) |
| prop:pair | [`ReversibleTimesChallenge.integrate_cfc_entry`](../lean/palomar/ReversibleTimes/Solution.lean#L555) |
| prop:pair | [`ReversibleTimesChallenge.pair_density_integrable`](../lean/palomar/ReversibleTimes/Solution.lean#L569) |
| prop:pair | [`ReversibleTimesChallenge.pair_density_integral`](../lean/palomar/ReversibleTimes/Solution.lean#L580) |
| prop:pair | [`ReversibleTimesChallenge.integrated_matrix_entry_integrable`](../lean/palomar/ReversibleTimes/Solution.lean#L597) |
| prop:pair | [`ReversibleTimesChallenge.integrated_matrix_entry`](../lean/palomar/ReversibleTimes/Solution.lean#L622) |
| prop:pair | [`ReversibleTimesChallenge.observed_pair_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L646) |
| prop:pair | [`ReversibleTimesChallenge.observed_pair_marginal`](../lean/palomar/ReversibleTimes/Solution.lean#L677) |
| prop:pair | [`ReversibleTimesChallenge.reversible_pair_marginal`](../lean/palomar/ReversibleTimes/Solution.lean#L694) |
| lem:triple | [`ReversibleTimesChallenge.mean_add`](../lean/palomar/ReversibleTimes/Solution.lean#L720) |
| lem:triple | [`ReversibleTimesChallenge.mean_const_mul`](../lean/palomar/ReversibleTimes/Solution.lean#L725) |
| lem:triple | [`ReversibleTimesChallenge.transport_formula`](../lean/palomar/ReversibleTimes/Solution.lean#L733) |
| lem:triple | [`ReversibleTimesChallenge.transport_centered`](../lean/palomar/ReversibleTimes/Solution.lean#L751) |
| lem:triple | [`ReversibleTimesChallenge.transport_const_mul`](../lean/palomar/ReversibleTimes/Solution.lean#L756) |
| lem:triple | [`ReversibleTimesChallenge.gene_triple_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L762) |
| lem:triple | [`ReversibleTimesChallenge.early_observation_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L793) |
| lem:triple | [`ReversibleTimesChallenge.late_observation_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L840) |
| lem:triple | [`ReversibleTimesChallenge.triple_observation_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L887) |
| thm:closed | [`ReversibleTimesChallenge.indicator_mean`](../lean/palomar/ReversibleTimes/Solution.lean#L894) |
| thm:closed | [`ReversibleTimesChallenge.indicator_second`](../lean/palomar/ReversibleTimes/Solution.lean#L901) |
| thm:closed | [`ReversibleTimesChallenge.indicator_third`](../lean/palomar/ReversibleTimes/Solution.lean#L913) |
| thm:closed | [`ReversibleTimesChallenge.exists_third_contrast`](../lean/palomar/ReversibleTimes/Solution.lean#L926) |
| thm:closed | [`ReversibleTimesChallenge.binary_symmetric_third_zero`](../lean/palomar/ReversibleTimes/Solution.lean#L947) |
| thm:closed | [`ReversibleTimesChallenge.pair_observation_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L956) |
| thm:closed | [`ReversibleTimesChallenge.normalized_pair_observation`](../lean/palomar/ReversibleTimes/Solution.lean#L985) |
| thm:closed | [`ReversibleTimesChallenge.normalized_triple_observation`](../lean/palomar/ReversibleTimes/Solution.lean#L992) |
| thm:closed | [`ReversibleTimesChallenge.triple_mode_pos`](../lean/palomar/ReversibleTimes/Solution.lean#L1000) |
| thm:closed | [`ReversibleTimesChallenge.f81_observable_ratio`](../lean/palomar/ReversibleTimes/Solution.lean#L1005) |
| thm:closed | [`ReversibleTimesChallenge.f81_ratio_excess`](../lean/palomar/ReversibleTimes/Solution.lean#L1025) |
| thm:closed | [`ReversibleTimesChallenge.f81_ratio_gt_one`](../lean/palomar/ReversibleTimes/Solution.lean#L1031) |
| thm:closed | [`ReversibleTimesChallenge.f81_population_inverse`](../lean/palomar/ReversibleTimes/Solution.lean#L1037) |
| thm:closed | [`ReversibleTimesChallenge.f81_recover_population`](../lean/palomar/ReversibleTimes/Solution.lean#L1051) |
| thm:closed | [`ReversibleTimesChallenge.f81_parameters_identified`](../lean/palomar/ReversibleTimes/Solution.lean#L1058) |
| thm:closed | [`ReversibleTimesChallenge.f81_data_identified`](../lean/palomar/ReversibleTimes/Solution.lean#L1075) |
| thm:fibre | [`ReversibleTimesChallenge.one_rate_spectral_sum`](../lean/palomar/ReversibleTimes/Solution.lean#L1094) |
| thm:fibre | [`ReversibleTimesChallenge.one_rate_generator`](../lean/palomar/ReversibleTimes/Solution.lean#L1109) |
| thm:fibre | [`ReversibleTimesChallenge.normalized_f81_rate`](../lean/palomar/ReversibleTimes/Solution.lean#L1129) |
| thm:fibre | [`ReversibleTimesChallenge.f81_rate_from_normalization`](../lean/palomar/ReversibleTimes/Solution.lean#L1140) |
| prop:unfinished | [`ReversibleTimesChallenge.three_survival_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L1157) |
| prop:unfinished | [`ReversibleTimesChallenge.unfinished_exact`](../lean/palomar/ReversibleTimes/Solution.lean#L1178) |
| prop:unfinished | [`ReversibleTimesChallenge.unfinished_bounds`](../lean/palomar/ReversibleTimes/Solution.lean#L1184) |
| prop:unfinished | [`ReversibleTimesChallenge.unfinished_error`](../lean/palomar/ReversibleTimes/Solution.lean#L1202) |
| prop:unfinished | [`ReversibleTimesChallenge.separated_after_truncation`](../lean/palomar/ReversibleTimes/Solution.lean#L1210) |
