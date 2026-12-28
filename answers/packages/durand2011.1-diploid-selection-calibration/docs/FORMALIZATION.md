# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/DSelection/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/DSelection/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/DSelection/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Terminal comparison (`thm:terminal`) | [Terminal](../lean/DSelection/Terminal.lean) | `centered_comparison`, `terminal_response` |
| Weighted choices (`lem:weights`) | [Process](../lean/DSelection/Process.lean) | `avg_reweight`, `reweight_law`, `general_reweight`, `marginal_viability`, `additive_viability`, `selected_change`, `offspring_choices` |
| Weighted choices (`lem:weights`) | [Terminal](../lean/DSelection/Terminal.lean) | `any_joint_laws` |
| Finite history response (`thm:response`) | [Process](../lean/DSelection/Process.lean) | `transition_law`, `history_law`, `history_center`, `payoff_response`, `ratio_response` |
| Finite history response (`thm:response`) | [Terminal](../lean/DSelection/Terminal.lean) | `conditioning_response` |
| Upper-set test (`lem:upper`) | [Threshold](../lean/DSelection/Threshold.lean) | `upper_set_test`, `fitness_threshold` |
| Sharp response under order constraints (`thm:policy`) | [Threshold](../lean/DSelection/Threshold.lean) | `threshold_policy`, `history_zero`, `threshold_ratio`, `finite_policies`, `optimal_policy` |
| All attainable conditional means (`thm:panel`) | [Bounds](../lean/DSelection/Bounds.lean) | `shares`, `panel_bound`, `sharp_panel`, `attainable_panel` |
| Chromosome coupling (`thm:order`) | [Directional](../lean/DSelection/Directional.lean) | `more_derived`, `ratio_bounds`, `ratio_monotone`, `centered_order`, `conditional_monotone`, `directional_response`, `ratio_uninformative`, `conditional_tail_order` |
| Short panels (`thm:short`) | [Small](../lean/DSelection/Small.lean) | `antisymmetric_average`, `tally_bound`, `tally_difference`, `zero_tally_order`, `score_antisymmetric`, `full_mask_pair`, `paired_marginal`, `one_active`, `short_panel` |
| Additive selection can reverse the sign (`thm:linked`) | [Linked](../lean/DSelection/Linked.lean) | `viability_positive`, `viability_increasing`, `linked_law`, `linked_marginal`, `linked_identities`, `linked_response`, `linked_reversal` |
| Pattern factorization (`thm:factor`) | [Calibration](../lean/DSelection/Calibration.lean) | `diploid_frequency`, `scale_invariance`, `ordered_pair_sign` |
| Pattern factorization (`thm:factor`) | [Main](../lean/DSelection/Main.lean) | `pattern_factorization`, `local_contrast` |
| Two-moment reduction (`thm:moments`) | [Main](../lean/DSelection/Main.lean) | `finite_spectrum_reduction`, `physical_spectrum_reduction`, `spectrum_moments_pos`, `moments_realized`, `moment_to_locus` |
| Exact attainable interval (`thm:interval`) | [Main](../lean/DSelection/Main.lean) | `endpoint_gaps`, `bounds_increasing`, `bounds_decreasing`, `interpolate_endpoints` |
| Exact attainable interval (`thm:interval`) | [Calibration](../lean/DSelection/Calibration.lean) | `interval_witness` |
| Universal calibration and correction (`thm:universal`) | [Main](../lean/DSelection/Main.lean) | `spectrum_independent_iff`, `constant_spectrum_iff`, `inverse_odds_correction`, `finite_correction` |
| Cumulative selection dose (`thm:dose`) | [Main](../lean/DSelection/Main.lean) | `multiplicative_selection`, `tilt_composition`, `cumulative_selection_formula`, `tilt_pattern_ratio`, `dose_contrast`, `finite_dose_ratio`, `two_sided_ratio`, `two_sided_contrast`, `finite_two_sided_ratio` |
| Full contrast range without migration (`thm:range`) | [Main](../lean/DSelection/Main.lean) | `every_interior_contrast` |
| Full contrast range without migration (`thm:range`) | [Calibration](../lean/DSelection/Calibration.lean) | `attainable_dose` |
| Ordered informative-outcome likelihood (`thm:likelihood`) | [Main](../lean/DSelection/Main.lean) | `informative_probability`, `word_mass_formula` |
| Ordered informative-outcome likelihood (`thm:likelihood`) | [Calibration](../lean/DSelection/Calibration.lean) | `ordered_odds` |
| Two-sister classification and three-frequency certificate (`thm:two`) | [Main](../lean/DSelection/Main.lean) | `pair_pattern_difference`, `two_sister_three_point_iff`, `two_sister_all_frequencies_iff`, `two_sister_interior_iff`, `pair_pattern_ratio_iff`, `two_sister_universal_iff` |
| Complete finite law (`thm:finite-law`) | [FiniteLoci](../lean/DSelection/FiniteLoci.lean) | `selection_trial_valid`, `count_table_exact`, `count_experiment_normalized`, `count_experiment_nonnegative`, `count_total_bernoulli`, `all_uninformative_probability`, `nonempty_conditioning_positive`, `conditional_tail_table`, `count_generating_function` |
| Exact mean and pairwise ratio bias (`thm:finite-mean`) | [FiniteLoci](../lean/DSelection/FiniteLoci.lean) | `signed_count_step`, `finite_score_identity`, `sampled_mean_formula`, `informative_weight_sum`, `reciprocal_weights_positive`, `leave_one_out_difference`, `bernoulli_order_invariant`, `pairwise_bias_identity`, `concordant_bias_nonnegative`, `local_contrast_difference`, `common_contrast_sample_mean` |
| Exact mean and pairwise ratio bias (`thm:finite-mean`) | [Positions](../lean/DSelection/Positions.lean) | `positional_difference`, `position_positive`, `position_total`, `position_mean`, `position_count`, `positional_bias` |
| A biological open family of sign reversals (`thm:reversal`) | [FiniteLoci](../lean/DSelection/FiniteLoci.lean) | `two_locus_sample_mean`, `biological_two_locus_formulas`, `biological_sign_reversal_iff`, `interior_biological_sign_reversal` |

## Probability and selection

[ProcessDefs](../lean/DSelection/ProcessDefs.lean) defines terminal counts, observation, the conditional payoff and `Stage.valid`. Each neutral row has mass one and each nonnegative fitness row has strictly positive neutral mean. The payoff recursion compares a finite sequence of such choices. Histories may be stored as part of the state. To use stage-specific orders with `cutVersion`, include the stage in the state and extend each order by leaving unused destinations unconstrained. Negating the numerator in `optimal_policy` gives the minimum.

The coupling theorem uses the same first and third chromosomes on both sides. The short-panel theorem proves nonnegativity before division by the observation probability for every fixed third chromosome. The paper averages over an independent mask. [LinkedDefs](../lean/DSelection/LinkedDefs.lean) gives the additive breeding score, haplotype frequencies and mask mixture for the sign reversal. [BoundsDefs](../lean/DSelection/BoundsDefs.lean) defines the count moments and their realizing endpoint law. Its feasibility conditions concern arbitrary count laws.

## Calibration and independent sites

[Defs](../lean/DSelection/Defs.lean) defines the physical site model, the expected pattern counts and the independent categorical experiment. The spectrum weights are deterministic class weights. Each actual position in the sampled list contributes once. [PositionDefs](../lean/DSelection/PositionDefs.lean) indexes leave-out weights by list position. Permutation invariance makes deletion of equal trials interchangeable. The double sum in `positional_bias` counts both orders of each pair and has zero diagonal.

Lean uses total real division. Statistical interpretations require valid probabilities and positive conditioning mass. The paper interprets the finite rows biologically and discusses arithmetic costs. Continuous genealogies enter only through their induced panel probabilities. Python implementations and parameter estimation are outside the Lean proof.
