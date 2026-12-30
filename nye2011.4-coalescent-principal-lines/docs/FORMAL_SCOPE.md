# Formal scope and correspondence

Status: source-reviewed, uncompiled draft. Every listed declaration has a complete proof body, and independent Challenge/Solution copies are generated literally. No kernel verification is claimed.

## Proved interfaces

- The finite observations are actual Fin3-labelled radii and their normalized sums. Projection coordinates, original anchor scores, centered variance, and their identities are proved.
- The explicit MSC moment table, covariance forms, exponential parameter relation, threshold, critical jump, and star decomposition are algebraically linked. The table is not a hidden promise about a custom probability object.
- `iid_vector_clt` applies Mathlib’s scalar iid CLT and Cramér–Wold to real finite-dimensional inner-product-space observations. Scalar Gaussian laws specify the proposed limit with matching variances; no vector CLT is assumed. Folded and three-way mappings prove actual weak convergence.
- The two-atom law is an actual integral and weak-convergence theorem, including transport from an almost-sure approximation and positive quadratic variation. The displayed majority probabilities and approximation are explicit inputs.
- Bootstrap CDF transport is an actual weak-convergence implication, and the probability-integral transform is an actual measure CDF identity. The shifted-fold algebra makes the centering distinction explicit.

## Mathematical bridges not mechanized here

The paper supplies or cites the MSC clock construction/density integration, metric projection and geodesic product interpretation, Gaussian covariance-law construction and zero-covariance independence, strong laws, the particular anchor-ratio and centering stochastic remainders, conditional empirical bootstrap CLT, count/triangular Bernoulli CLT, recurrence, and adaptive-selector asymptotics. These are not custom axioms in the Lean source. The formal theorem conclusions match their stated hypotheses; they should not be described as a fully mechanized MSC or bootstrap library.

The source-prior density and generic probability principles are existing background. The proposed model-specific conclusions and their complete paper proofs remain subject to independent human review.

## Public targets

- `pair_coordinate_difference`
- `pair_coordinate_square`
- `sample_mean_centered_square`
- `empirical_projection_mean_eq`
- `empirical_projection_second_eq`
- `empirical_projected_score_eq`
- `empirical_centering_identity`
- `empirical_centered_pair_score_eq`
- `fixed_center_remainder`
- `max_folded_identity`
- `min_folded_identity`
- `ray_zero_score_is_maximum`
- `ray_zero_score_folded`
- `origin_score_complement`
- `origin_score_when_concordant_largest`
- `residual_minimum_when_concordant_largest`
- `moment_mass_one`
- `moment_first_difference`
- `moment_total_second`
- `concordant_second_gap`
- `concordant_second_strict`
- `majority_threshold`
- `population_pair_score_polynomial`
- `critical_concordant_probability`
- `critical_conditional_mean`
- `critical_origin_score`
- `critical_majority_score`
- `critical_score_jump`
- `critical_score_jump_positive`
- `frechet_anchor_score`
- `critical_frechet_score`
- `centered_population_score`
- `centered_population_preference`
- `critical_centered_score`
- `discordant_average_difference_covariance`
- `discordant_average_variance`
- `discordant_half_difference_variance`
- `root_score_average_variance`
- `root_score_average_difference_covariance`
- `anchored_discordant_half_difference_variance`
- `centered_symmetric_variance`
- `conditional_mean_equation`
- `star_covariance_entries`
- `star_covariance_decomposition`
- `minimum_common_shift`
- `star_score_decomposition`
- `nonnegative_affine_velocity_eq_zero`
- `coalescent_exp_bounds`
- `critical_exponential`
- `coalescent_majority_threshold`
- `coalescent_concordant_preference`
- `actual_critical_jump_positive`
- `iid_vector_clt`
- `iid_folded_clt`
- `iid_threeway_clt`
- `sampling_limit_with_remainder`
- `binary_score_integral`
- `binary_score_weak_limit`
- `score_two_atom_limit`
- `binary_score_variation`
- `binary_score_variation_pos`
- `probability_integral_transform`
- `bootstrap_probability_limit`
- `shifted_fold_identity`
- `symmetrized_fold_identity`
- `shifted_fold_not_constant`
