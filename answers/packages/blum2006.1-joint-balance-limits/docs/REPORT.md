# Proof and verification scope

\(B_1\) omits the root and uses fringe height counted in edges. The corrected ratios use the same numerator because the equal split has zero imbalance. The rescaled-score mean divides by the eligible-fork count. The weighted mean divides by the sum of the correction weights. [Purvis, Katzourakis and Agapow, pp. 101 and 102](https://doi.org/10.1006/jtbi.2001.2443)

| Lean declaration | Scope |
|---|---|
| `eligible_count_bound` and `weighted_count_bound` | The eligible count plus one is at least one third of the leaf count, and the total weight is at least three quarters of the eligible count. |
| `fringe_sizes_and_heights` and `fringe_values` | The explicit replacement fringes preserve leaf count and height, and their score vectors are calculated directly from the tree definitions. |
| `fringe_determinant` | Their score-difference determinant is \(1/96\). |
| `covariance_partial_fractions` and `covariance_constant_arithmetic` | Each adjacent even and odd covariance pair gives the stated rational decomposition and the algebraic constant after harmonic summation. |

The manuscript establishes the uniform split moments, finite covariance sums, conditional fringe substitution, bounded-toll contraction, and passage to the jointly normalized limits. The checker enumerates plane Yule trees with exact probabilities and compares covariances with the fringe formula. The final comparison with the infinite series uses numerical summation.
