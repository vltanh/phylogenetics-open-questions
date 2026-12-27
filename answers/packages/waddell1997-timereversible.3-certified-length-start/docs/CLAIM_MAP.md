# Lean claim map

| Manuscript scope | Lean declaration | Hypotheses and conclusion |
| --- | --- | --- |
| Theorem 1, functional calculus | `RateStart.frobenius_spectral_lipschitz` | Finite real orthogonal spectra and a scalar Lipschitz bound give the matrix Frobenius bound. |
| Theorem 1, clipping and spectral margin | `RateStart.clipping_contracts_to_feasible`, `RateStart.spectral_margin` | Clipping contracts squared Frobenius distance to a feasible spectrum. The observed lower margin and perturbation bound imply a lower bound for the population spectrum. |
| Theorem 1, corrected distance | `RateStart.corrected_distance_bound` | A deterministic compressed perturbation bound and scalar Lipschitz constant give a trace error bound. |
| Theorem 2, constrained weighted fit | `RateStart.image_projection_bound`, `RateStart.branch_coordinate_bound` | The design matrix absorbs the square roots of the weights. A nonnegative minimizer and, for the coordinate estimate, a left inverse give the stated error bounds. |
| Theorem 2, feasible unconstrained fit | `RateStart.linear_inverse_row_bound` | A linear estimator with the left inverse gives a bound using the absolute coefficients of its row. |
| Section 2, gamma with invariants | `RateStart.gamma_all_sites_inverse` | For a positive shape and invariant mass below one, the displayed scalar inverse recovers the nonpositive input. |
| Section 4, parsimony bias | `RateStart.symmetric_star_parsimony_bias` | For a finite rate mixture with independently sampled tips conditional on the class and a fixed true root, the expected mismatch per tip decreases strictly. A positive-weight class must assign positive probability to an alternative state. |

The population transform, sampling concentration, tree path rank, numerical rate laws, and the passage from the parsimony mismatch to length bias appear in the manuscript. The Python checks use synthetic tables and alignments.
