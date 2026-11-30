# Theorem and formalization map

All proof sources are uncompiled. The Challenge imports only Mathlib and contains the exact shared definitions. Every submitted signature matches its library and Solution header.

**Question status: Claimed.** The requested upper-cap removal is established by
Theorem 3 and Proposition 5, with consistency in Theorem 6. This classification
does not assert Lean kernel verification or settle the separate adaptive-rate
questions.

| Paper result | Lean target | Module |
| --- | --- | --- |
| Lemma 1: binary pruning-expression edge count | `edge_count` | `Model` |
| Lemma 1: stochastic pruning stays in the unit interval | `matrix_unit` | `Markov` |
| Lemma 1: recursive pendant floor | `matrix_floor` | `Markov` |
| Lemma 1: whole-pattern lower and upper bounds | `matrix_bounds` | `Markov` |
| Lemma 1: transition-matrix Lipschitz bound | `matrix_lipschitz` | `Markov` |
| Lemma 1: bounded negative log score | `matrix_loss_bounds` | `Markov` |
| Lemma 1: log-score Lipschitz bound | `matrix_loss_lipschitz` | `Markov` |
| Lemma 1: semigroup floor for every length at least e | `semigroup_pendant_floor` | `Markov` |
| Lemma 2: coordinate grid cover | `grid_cover` | `Concentration` |
| Lemma 2: representatives are actual original parameters | `finite_parameter_net` | `Concentration` |
| Lemma 2: Hoeffding for independent bounded scores | `bounded_mean_tail` | `Concentration` |
| Lemma 2: finite-net probability bound | `finite_net_tail` | `Concentration` |
| Theorem 3: uniform concentration with no upper edge cap | `markov_uniform_tail` | `Markov` |
| Corollary 4: exact exponential-tail calibration | `confidence_calibration` | `Concentration` |
| Corollary 4: explicit mesh error | `mesh_bias` | `Concentration` |
| Proposition 5: existence with compact penalty sublevels | `minimizer_exists` | `Regularization` |
| Proposition 5: approximate-minimum comparison | `basic_inequality` | `Regularization` |
| Proposition 5: concentration-based penalty localization | `penalty_localization` | `Regularization` |
| Proposition 5: localization from the observed objective | `observed_localization` | `Regularization` |
| Proposition 5: observable bounded-search radius | `observed_radius` | `Regularization` |
| Proposition 5: observable cap on every branch coordinate | `observed_coordinate_cap` | `Regularization` |
| Proposition 5: squared guide distance in a proper space | `squared_distance_compact` | `Regularization` |
| Theorem 6: loss separation on compact sublevels | `compact_separation` | `Regularization` |
| Theorem 6: pathwise consistency of approximate minima | `regularized_consistency` | `Regularization` |
| Theorem 6: summable outer-probability bounds | `ae_uniform_from_tail` | `Regularization` |
| Theorem 6: almost-sure consistency | `ae_regularized_consistency` | `Regularization` |
| Proposition 7: conditional parameter rate | `localized_rate` | `Regularization` |
| Proposition 8: literal equal-input transition kernel | `refresh_kernel` | `Model` |
| Proposition 8: equal-input pattern floor | `site_bounds` | `Model` |
| Proposition 8: equal-input Lipschitz improvement | `site_lipschitz` | `Model` |
| Proposition 8: equal-input log range | `loss_bounds` | `Model` |
| Proposition 8: equal-input log Lipschitz bound | `loss_lipschitz` | `Model` |
| Proposition 8: smaller equal-input net | `uniform_tail` | `Concentration` |

## Exact background boundary

`Tree` is an explicit binary pruning expression. Bounds hold even for repeated labels. To identify it with an ordinary site-pattern probability law, taxon labels must occur once and the root/edge construction must match the intended graph. This standard normalization and graph identification is cited background, not a custom axiom in Lean.

The semigroup lemma assumes nonnegative stochastic kernels, the semigroup identity, and an entry floor at the known pendant minimum. Its proof derives the floor for every larger length. The construction and positivity of `exp(tQ)` for an irreducible CTMC are classical inputs, not formalized here.

The statistical theorem ranges over any nonempty actual parameter family. The selected net representative remains in that family, including when all allowed branch lengths are finite. It does not replace finite models by infinite-edge boundary points.

The consistency theorem states compact penalty sublevels, continuity and a unique population minimum as hypotheses. BHV properness, the closed pendant-floor subspace, ordinary topology counts, and the identifiability of finite fixed-model phylogenies instantiate those hypotheses using cited background. No assertion of these facts is hidden in a new axiom.

The coordinate-cap theorem allows any feasible reference parameter and an
arbitrary penalty centre. Its coordinate-to-radius inequality is explicit.
For BHV trees it follows from the cited branch-score inequality
`|w_s(x)-w_s(g)| <= d_BHV(x,g)` (Dinh et al., Section 2.2), so the guide need not
satisfy the pendant constraint. The statistical and algebraic cap conclusion
is proved in the new target; the BHV coordinate identification is background.

The conditional rate explicitly requires an inverse inequality on the localized sublevel. No claim of uniform inversion over arbitrarily long true trees, or of all original adaptive-fast-convergence constants, is made.

The displayed exact confidence calibration and mesh inequality are formal targets. The paper's familiar logarithmic big-O simplifications use standard real asymptotics and are identified as explanatory specializations.
