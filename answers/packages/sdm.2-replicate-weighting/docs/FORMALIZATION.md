# Lean scope

Finite matrix indices represent slots, sources, contrasts and
normalized tangent directions. Probability statements use
entrywise integrals and componentwise square integrability.

- `covariance_in_span` proves that covariance in the allowed
  nuisance span vanishes after applying the contrast.
- `population_gram` isolates the noise Gram in the expected
  ordinary objective. `population_bias_criterion` characterizes
  the interior optimum, and `two_source_population_solution`
  gives the scalar minimizer under the two-source variance model.
- `corrected_expectation` proves the noiseless expectation for
  repeats with a common mean and pairwise independence.
  `streaming_identity` justifies the removal of same-panel terms.
- `tangent_normal_minimizer` proves that a normalized stationary
  point is the unique minimizer when the Hessian is positive
  definite on the tangent space.

The manuscript gives the generalized least-squares profile value,
the reduction to the two-source variance model, the spectral
perturbation bound and the consistency argument. The executable
builds a rational contrast basis, accumulates the corrected Gram and
solves the tangent normal equations using exact rational arithmetic.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```
