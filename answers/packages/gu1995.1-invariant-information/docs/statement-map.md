# Paper / Lean correspondence

Every numbered result is covered below. Each target has the same explicit statement in the independent Challenge and candidate Solution. Canonical definitions are copied literally into the Challenge; it imports no project module.

| Paper | Canonical declaration | Module |
|---|---|---|
| Theorem 2.1 | `InvariantInfo.wedge_identity` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.wedge_nonneg` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.fisherWW_formula` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.fisherWA_formula` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.fisherAA_formula` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.fisherAA_wedge` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.efficientInfo_formula` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.fisher_determinant` | `Algebra.lean` |
| Theorem 2.1 | `InvariantInfo.profiled_denominator_pos` | `Algebra.lean` |
| Lemma 2.2 | `InvariantInfo.rawTripod_class_formula` | `JC.lean` |
| Lemma 2.2 | `InvariantInfo.jc_laplace_polynomial` | `JC.lean` |
| Lemma 2.2 | `InvariantInfo.gamma_class_law_formula` | `JC.lean` |
| Lemma 2.2 | `InvariantInfo.gamma_class_law_mass` | `JC.lean` |
| Lemma 2.2 | `InvariantInfo.labelled_likelihood_factorization` | `JC.lean` |
| Lemma 2.2 | `InvariantInfo.labelled_information_reduction` | `JC.lean` |
| Lemma 3.1 | `InvariantInfo.deficit_hasDerivAt` | `Gamma.lean` |
| Lemma 3.1 | `InvariantInfo.slope_hasDerivAt` | `Gamma.lean` |
| Lemma 3.1 | `InvariantInfo.gamma_probability_remainder` | `Gamma.lean` |
| Lemma 3.1 | `InvariantInfo.gamma_derivative_remainder` | `Gamma.lean` |
| Lemma 3.2 | `InvariantInfo.cross_limit` | `Asymptotic.lean` |
| Lemma 3.2 | `InvariantInfo.scaled_wedge_limit` | `Asymptotic.lean` |
| Lemma 3.2 | `InvariantInfo.scaled_energy_limit` | `Asymptotic.lean` |
| Lemma 3.2 | `InvariantInfo.profiled_denominator_limit` | `Asymptotic.lean` |
| Lemma 3.2 | `InvariantInfo.mass_scaled_limit` | `Asymptotic.lean` |
| Lemma 3.2 | `InvariantInfo.mass_zero` | `Asymptotic.lean` |
| Theorem 3.3 | `InvariantInfo.efficient_information_limit` | `Asymptotic.lean` |
| Theorem 3.3 | `InvariantInfo.known_information_limit` | `Asymptotic.lean` |
| Theorem 3.3 | `InvariantInfo.eventually_probability_positive` | `Asymptotic.lean` |
| Theorem 3.3 | `InvariantInfo.spectral_information_limit` | `Asymptotic.lean` |
| Theorem 3.3 | `InvariantInfo.spectral_known_limit` | `Asymptotic.lean` |
| Theorem 3.3 | `InvariantInfo.spectral_hasDerivAt` | `Asymptotic.lean` |
| Lemma 4.1 | `InvariantInfo.jc_leading_values` | `JC.lean` |
| Lemma 4.1 | `InvariantInfo.jc_leading_sum` | `JC.lean` |
| Lemma 4.1 | `InvariantInfo.jc_constant_formula` | `JC.lean` |
| Lemma 4.1 | `InvariantInfo.gamma_class_law_eventually_positive` | `JC.lean` |
| Theorem 4.2 | `InvariantInfo.jc_efficient_information_limit` | `JC.lean` |
| Theorem 4.2 | `InvariantInfo.jc_known_information_limit` | `JC.lean` |
| Theorem 4.2 | `InvariantInfo.jc_relative_efficiency_limit` | `JC.lean` |
| Corollary 4.3 | `InvariantInfo.jc_constant_positive` | `JC.lean` |
| Corollary 4.3 | `InvariantInfo.jc_constant_lower_bound` | `JC.lean` |
| Corollary 4.3 | `InvariantInfo.jc_constant_minimizers` | `JC.lean` |

## Scope and model boundary

`shape t = exp (-t)` expresses all limits as `t → +∞`; this is the exact reparametrization `alpha → 0+`. Main JC limits allow any `w > 0`; the physical mixture is their specialization to `0 < w < 1`. Pendant lengths remain known and fixed. `slope` is proved to be the actual shape derivative; neither the asymptotic expansion nor the main limit is a definition or assumption in the spectral or JC theorems.

The gamma density/Laplace integral is classical modeling background and is not formalized. The formal observational law starts from its explicit Laplace expression. The raw JC transition polynomial, Laplace substitution, normalization, grouping likelihood, Fisher equality, all analytic expansions, coefficient formula, positivity, and sharp bound are explicit targets.

No estimator, minimax theorem, Cramer–Rao attainability assertion, unknown-length recovery theorem, or discrete-gamma approximation theorem is claimed.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
