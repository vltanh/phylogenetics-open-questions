# Lean scope

| Declaration in `ClockStretchSolution` | Manuscript correspondence |
| --- | --- |
| `stretch_stability` | Inequality (1), log-stretch is 1-Lipschitz in the log-distance error |
| `signal_to_log_budget` | Theorem 2, the inverse of a strictly increasing signal respects the two-sided tolerance |
| `preserve_grid_moments_locally` | Theorem 4, positive normalized mean-one grid weights reproduce the moment vector under nearby exponent changes |
| `jc_star_matching_law` | Theorem 4 on stars, equality of moments at pendant sums gives equality of the pattern law |
| `bounded_rate_log_stretch` | Section 4, centering the one-sided band reduces the log-stretch error to half its width |

Lean proves grid invertibility using the polynomial root count at the distinct transformed exponents and the double root at one. Continuity of the inverse then preserves positivity. For JC stars, expansion of the terminal factors gives a constant term, vanishing singleton terms and the matched Laplace moments.

The [manuscript](paper.pdf) gives the compact-sieve consistency argument using published GTR plus Gamma identification, the probabilistic sample bounds, the general-tree Fourier and graph bridges, and the improving direction for the bounded-rate estimate. The kernel targets give the finite-dimensional identities and conditional inequalities listed above.
