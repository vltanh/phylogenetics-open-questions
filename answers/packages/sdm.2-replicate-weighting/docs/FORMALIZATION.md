# Lean statement correspondence and unfinished work

| Manuscript | Main draft declarations in `SDMWeightsChallenge` |
| --- | --- |
| Lemma 1, exact profile and nuisance covariance | `covariance_profile`, `covariance_in_span` |
| Theorem 2, ordinary weighted bias condition and two-source calculation | `population_gram`, `population_bias_criterion`, `two_source_population_solution` |
| Theorem 3, independent-repeat correction and accumulation | `corrected_expectation`, `streaming_identity` |
| Theorem 4, unique affine minimizer, error bound and positivity | `stable_minimizer` |

Finite matrix indices represent slots, loci, contrasts and normalized directions. The nuisance basis spans the pair-consensus and allowed-offset effects and is tied to the contrast matrix by its kernel. Distances enter as a one-slot-per-source design matrix. The probability declarations integrate matrix entries and take square integrability componentwise. The two-source declaration covers the final scalar minimization. Deriving its scalar coefficients from the identical-coverage covariance model and proving the almost-sure convergence corollary remain outside the draft declarations.

All eight Solution proof bodies are unfinished. These include the orthogonality argument for the covariance profile, the probabilistic product identity for independent repeats and the constrained matrix perturbation bound. The exact rational prototype adds construction of the nuisance basis, a positive-definite check and the normalization solve. The implementation and its storage bound have no Lean verification. Lean and Comparator execution were deferred.
