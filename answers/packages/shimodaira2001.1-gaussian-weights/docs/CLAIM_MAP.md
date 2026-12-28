# Manuscript and Lean statements

| Manuscript result | Declaration in `ShimodairaWeights` |
| --- | --- |
| Section 1, all-tie coverage for each designated best model | `all_tie_controls_coverage` |
| Equation (1), retention under an independent single-challenger shift | `independent_single_challenger` |
| Theorem 1, strictly increasing Gaussian ratio with open unit range | `gaussian_ratio_increases` |
| Theorem 1, existence and uniqueness of the equalized minimax row | `equalized_minimax` |
| Theorem 1, the common MS cutoff for equal standardized shifts | `equal_standardized_shifts` |
| Theorem 2, comparison of the limiting expected sizes once the limit formulas hold | `limiting_size_reverses` |
| Theorem 3, feasible grid optimum and uniform additive risk bound | `grid_coverage_and_risk` |
| Theorem 3, approximation by finite feasible cutoffs from full support | `finite_cutoffs_approximate` |

The Gaussian ratio proof uses the derivative of the CDF and a strict likelihood-ratio bound on a lower tail. For the grid bound, the shifted marginal interval estimate follows from Hölder's inequality at exponents two and two, then a union bound handles arbitrary dependence. The theorem uses standard normal marginal distributions. The finite-cutoff approximation assumes positive measure for every nonempty open set.

The manuscript supplies the finite-row quantile and retention convergence that turns the limiting inequalities into strict comparisons at sufficiently large finite variance. It also identifies the corresponding positive-definite score covariance. Separate quadratures check the finite example at standard deviations `(0,1,40)` in floating-point arithmetic.
