# Proof alignment

Lean verifies the count-vector recurrence, transition bound, low-scale identities, conditional inversions and positive collision. The general identification theorem, dimension obstruction and finite-grid inverse are manuscript results. The rational implementation has independent enumeration tests.

## Model and exact alignment

`Defs.lean` defines a count-vector sum `enumeration` independently of `dynamic`. `response` is the multinomial law with uniform random tie weights. It does not define correctness by equating the algorithm with itself. `algorithm_exact` follows by two different constructions meeting at the coefficient of a product of explicit polynomials.

| Paper result | Main proof declarations | Proof method |
|---|---|---|
| Theorem 1 | `coeff2_rivals_eq_enumeration`, `dynamic_eq_coeff2`, `algorithm_exact` | Expand the finite product; extract the two coefficients; induction on the rival list and coefficient convolution |
| Proposition 2 | `cubic_transition_bound` | Bound the explicitly defined candidate count using natural-number division inequalities and sum the bound |
| Theorem 3 | `response_one`, `response_two`, `response_three`, `response_four` | Exact low-degree coefficient expansion and list-inductive elementary symmetric identities |
| Corollary 4 | `recover_square_sum`, `recover_cube_sum`, `recover_equal_rival_count`, `recover_effective_rival_count`, `effective_count_upper` | Field algebra under stated nonzero conditions; finite Cauchy–Schwarz |
| Proposition 5 | `collision_normalized`, `collision_positive`, `collision_first_three`, `collision_fourth_gap`, `no_universal_two_scale_predictor` | Exact rational substitutions and contradiction from identical inputs |

## Formal boundaries

- The algebraic finite count-vector law is the formal starting model. Construction of an iid probability space is outside scope.
- Uniform ties are formalized. Strict/weak variants in Python are supplementary diagnostics.
- All polynomial identities hold over the reals. Probabilities require the nonnegative normalized specialization stated in the paper.
- Lean division is total at zero. Ordinary division claims carry the paper's nonzero conditions; the effective-count identity's zero convention is stated explicitly.
- Proposition 2 formalizes the explicit transition-count inequality. The sparse Python control flow and bit complexity are not formally certified.
- No result asserts that a conditional bootstrap response is a calibrated confidence level, or establishes a generic reduction from parsimony/neighbor joining.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
