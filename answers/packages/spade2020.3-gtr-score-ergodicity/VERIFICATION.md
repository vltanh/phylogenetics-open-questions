# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Formal scope

Lean proves the backward-equation column bound, score and Gaussian inequalities, single-row comparison under the stated balance and diagonal hypotheses, transition shortening for a nonnegative semigroup with decreasing diagonal, finite product and supremum comparison, and the paired drift limit under normalized log-ratio convergence. The paper supplies the model construction, spectral and likelihood applications, escape-direction and small-set arguments, and applies external ergodicity criteria.

The library uses a minimum principle on a finite family of differentiable real functions. A negative minimum of an exponentially discounted function must occur at positive time. The column equation gives a strictly positive derivative there, contradicting the left derivative bound. Applying this to both the column and its complement proves the interval invariant. Detailed balance cancels the two orientations of every transition in the derivative of the weighted mean.

## Independent checks

The rational checks cover the reset decomposition, product rules with zero factors, weighted mixtures and the Gaussian contour inequality. The profile checks preserve stationary flows exactly, test the transition comparisons at the endpoint ratios and compare the paired drift integrand with the Metropolis acceptance formula. The numerical checks use SciPy to compare direct matrix exponentiation with the reset expression. They compare analytic derivatives of a likelihood with dependent rate mixtures against finite differences. The calculator in `checks/certificate.py` reports the minorization and exit rate parameters for a positive GTR generator.
