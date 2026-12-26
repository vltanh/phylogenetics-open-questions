# Proof alignment and review record

**Status: source-reviewed Lean draft, uncompiled.** The mathematical proof has been checked algebraically and against exact independent enumerations. No claim of Lean elaboration, kernel checking, successful axiom audit, comparator/NanoDa execution, human peer review, or Palomar acceptance is made.

## Model and exact alignment

`Defs.lean` defines a count-vector sum `enumeration` independently of `dynamic`. `response` is the multinomial law with uniform random tie weights. It does not define correctness by equating the algorithm with itself. `algorithm_exact` follows by two different constructions meeting at the coefficient of a product of explicit polynomials.

| Paper result | Main proof declarations | Proof method |
|---|---|---|
| Theorem 1 | `coeff2_rivals_eq_enumeration`, `dynamic_eq_coeff2`, `algorithm_exact` | Expand the finite product; extract the two coefficients; induction on the rival list and coefficient convolution |
| Proposition 2 | `cubic_transition_bound` | Bound the explicitly defined candidate count using natural-number division inequalities and sum the bound |
| Theorem 3 | `response_one`, `response_two`, `response_three`, `response_four` | Exact low-degree coefficient expansion and list-inductive elementary symmetric identities |
| Corollary 4 | `recover_square_sum`, `recover_cube_sum`, `recover_equal_rival_count`, `recover_effective_rival_count`, `effective_count_upper` | Field algebra under stated nonzero conditions; finite Cauchy–Schwarz |
| Proposition 5 | `collision_normalized`, `collision_positive`, `collision_first_three`, `collision_fourth_gap`, `no_universal_two_scale_predictor` | Exact rational substitutions and contradiction from identical inputs |

The independent Challenge imports only Mathlib and duplicates the shared definitions byte for byte. Solution imports the proof library and gives the exact same eighteen theorem headers. The comparator is configured to compare all eighteen targets. Static checks enforce definition/header synchronization and scan the proof library and Solution for admissions, new axioms, unsafe declarations, and native evaluation.

## Source review

Relevant APIs were inspected in pinned Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`: polynomial coefficient multiplication, finite sum coefficients, monomial products, `Fintype.prod_sum`, `Fin.prod_univ_fun_getElem`, finite Cauchy–Schwarz, and natural-division inequalities. The review corrected a normalization proof to substitute the linear hypothesis before ring normalization, synchronized all repeated collision rewrites, and checked the uniform-tie coefficient `1/(h+1)` throughout.

The two elementary identities are proved by list induction. No symmetric-polynomial theorem is assumed to obtain a desired bootstrap identity. The higher-dimensional identification argument is isolated in `RESEARCH_EXTENSION.md`; no generic theorem with an unproved applicability premise is advertised as a multinomial theorem.

The parent independently rechecked the third/fourth response formulas, tie convention, positive collision, and arithmetic-complexity qualifications. Finite validation uses both count-vector enumeration and ordered-word enumeration as independent oracles. These checks are evidence about arithmetic and implementation, not proof of every Lean tactic's elaboration.

## Formal boundaries

- The algebraic finite count-vector law is the formal starting model. Construction of an iid probability space is outside scope.
- Uniform ties are formalized. Strict/weak variants in Python are supplementary diagnostics.
- All polynomial identities hold over the reals. Probabilities require the nonnegative normalized specialization stated in the paper.
- Lean division is total at zero. Ordinary division claims carry the paper's nonzero conditions; the effective-count identity's zero convention is stated explicitly.
- Proposition 2 formalizes the explicit transition-count inequality. The sparse Python control flow and bit complexity are not formally certified.
- No result asserts that a conditional bootstrap response is a calibrated confidence level, or establishes a generic reduction from parsimony/neighbor joining.

## Gates deliberately pending

Run `lake build`, `lake env lean scripts/Audit.lean`, then the comparator with NanoDa before describing this draft as machine checked. Any remaining elaboration issue must be fixed and the archive rebuilt. The files are ready for review/submission preparation; successful validation or submission is not reported.
