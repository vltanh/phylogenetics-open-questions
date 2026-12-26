# Draft Lean scope

The eight statements use the same unordered distance coordinates, mask probabilities, product noise law, fixed pairs and quartet tie priorities as the manuscript.

| Manuscript | Draft target |
| --- | --- |
| Proposition 1, coefficient means and second moments | `coefficient_moments` |
| Theorem 2, mean and covariance update | `neutral_moments` |
| Corollary 3, finite-variance stationary laws away from the critical parameter | `stationary_iff_point` |
| Proposition 4, paired sweep with independent siblings | `independent_sweep` |
| Proposition 6, correspondence between the quartet NJ criterion and the split score | `quartet_score_rule` |
| Proposition 6, mask-conditional quartet probability | `quartet_survival_integral` |
| Proposition 7, parental and cross-mating topology probabilities | `decreasing_example`, `increasing_example` |

Each target has an explicit `sorry`. The paired bounds for coupled siblings, the all-taxon rational volume calculation, the quartet polynomial integration algorithm and the repair-free length bound remain in the paper. Lean compilation and Comparator checks were deferred.
