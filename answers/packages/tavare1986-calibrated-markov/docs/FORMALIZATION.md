# Proof map

The [mathematical account](../README.md) gives the model and the interpretation of the results.

## Calibrated ages from stationary determinant distances

Calibrated log-determinant dates under a shared stationary generator. The proofs cover the matrix determinant, margins, clock ratios, limit transfer and derivatives. Sampling convergence and the joint delta method enter through the mathematical account.

Compare fixed-age calibration, covariance across nodes, the ratio derivative and invalid empirical tables against explicit inputs and finite differences.

[Challenge](../lean/palomar/CalibratedAges/Challenge.lean) · [Solution](../lean/palomar/CalibratedAges/Solution.lean) · [Comparator](../lean/palomar/CalibratedAges/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| Population determinant and margins | [`CalibratedAgesChallenge.determinant_exponential`](../lean/palomar/CalibratedAges/Solution.lean#L14) |
| Population determinant and margins | [`CalibratedAgesChallenge.pair_determinant`](../lean/palomar/CalibratedAges/Solution.lean#L18) |
| Population determinant and margins | [`CalibratedAgesChallenge.pair_marginals`](../lean/palomar/CalibratedAges/Solution.lean#L22) |
| Population determinant and margins | [`CalibratedAgesChallenge.distance_margin_ratio`](../lean/palomar/CalibratedAges/Solution.lean#L27) |
| Population determinant and margins | [`CalibratedAgesChallenge.clock_distance_formula`](../lean/palomar/CalibratedAges/Solution.lean#L33) |
| Calibrated ages and limits | [`CalibratedAgesChallenge.mean_equal_distance`](../lean/palomar/CalibratedAges/Solution.lean#L38) |
| Calibrated ages and limits | [`CalibratedAgesChallenge.calibrated_clock_age`](../lean/palomar/CalibratedAges/Solution.lean#L42) |
| Calibrated ages and limits | [`CalibratedAgesChallenge.common_exit_distance`](../lean/palomar/CalibratedAges/Solution.lean#L50) |
| Calibrated ages and limits | [`CalibratedAgesChallenge.calibrated_clock_tendsto`](../lean/palomar/CalibratedAges/Solution.lean#L76) |
| Delta method derivatives | [`CalibratedAgesChallenge.directional_log_distance`](../lean/palomar/CalibratedAges/Solution.lean#L57) |
| Delta method derivatives | [`CalibratedAgesChallenge.cell_log_distance`](../lean/palomar/CalibratedAges/Solution.lean#L64) |
| Delta method derivatives | [`CalibratedAgesChallenge.date_ratio_derivative`](../lean/palomar/CalibratedAges/Solution.lean#L70) |

## Event and endpoint proportions in nucleotide substitution

The formal results separate normalized stationary event flux from conditional endpoint mismatch probabilities. They include finite detailed balance and an explicit Kimura calculation. The expected-count interpretation and the fitted models use the published theory.

Compare normalized event counts and finite endpoint kernels at the same path length under Kimura rates three and one.

[Challenge](../lean/palomar/SubstitutionClasses/Challenge.lean) · [Solution](../lean/palomar/SubstitutionClasses/Solution.lean) · [Comparator](../lean/palomar/SubstitutionClasses/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| Transition and transversion fluxes | [`SubstitutionClassesChallenge.classes_partition`](../lean/palomar/SubstitutionClasses/Solution.lean#L11) |
| Transition and transversion fluxes | [`SubstitutionClassesChallenge.classes_normalize`](../lean/palomar/SubstitutionClasses/Solution.lean#L15) |
| Transition and transversion fluxes | [`SubstitutionClassesChallenge.flux_nonnegative`](../lean/palomar/SubstitutionClasses/Solution.lean#L19) |
| Transition and transversion fluxes | [`SubstitutionClassesChallenge.amongChanges_scaled`](../lean/palomar/SubstitutionClasses/Solution.lean#L24) |
| Transition and transversion fluxes | [`SubstitutionClassesChallenge.event_probabilities`](../lean/palomar/SubstitutionClasses/Solution.lean#L28) |
| Endpoint probabilities and Kimura example | [`SubstitutionClassesChallenge.reversible_pair`](../lean/palomar/SubstitutionClasses/Solution.lean#L34) |
| Endpoint probabilities and Kimura example | [`SubstitutionClassesChallenge.path_scale`](../lean/palomar/SubstitutionClasses/Solution.lean#L38) |
| Endpoint probabilities and Kimura example | [`SubstitutionClassesChallenge.kimura_example_at_log_time`](../lean/palomar/SubstitutionClasses/Solution.lean#L42) |
