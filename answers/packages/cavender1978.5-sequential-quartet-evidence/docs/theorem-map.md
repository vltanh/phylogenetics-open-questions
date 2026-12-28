# Manuscript to Lean statement map

All 30 formal targets passed the pinned Lean build and local axiom audit. All target statements occur verbatim in both standalone Palomar files. `Challenge.lean` independently copies the canonical definitions and imports no project proof module. `Solution.lean` proves those targets from the library.

| Manuscript result | Principal Lean declarations | Scope |
|---|---|---|
| Lemma 2.1: raw model and ternary observation | `raw_eq_fourier`, `raw13_eq_fourier`, `raw14_eq_fourier`, `contrast_ternary` | Five independent edge spins, normalized patterns, all three topologies |
| Lemma 2.1: exact observed probabilities | `observed_plus`, `observed_minus`, `observed_zero`, `observed_correct_split`, `observed_wrong_split`, `observed_third_split` | Finite sums, not assumed moment relations |
| Lemma 2.1: mean and activity | `signal_formula`, `activity_formula` | Correct pendant-product indexing `a*d`, `b*c` |
| Theorem 3.1: exact null hull | `null_law_in_triangle`, `null_vertices`, `null_convex_coefficients` | Actual family containment, attained vertices, explicit barycentric certificate |
| Theorem 4.1: all evidence factors | `admissible_iff_universal`, `actual_family_iff` | Necessary and sufficient constraints for the entire closed null family |
| Proposition 4.2: undominated face | `closed_frontier`, `frontier_undominated` | Domination and impossibility of strict coordinatewise improvement; four corner coordinates follow by solving its displayed two-variable linear inequalities |
| Theorem 5.1: sequential validity | `finite_hitting_bound`, `anytime_bound`, `cfn_anytime_bound` | Actual finite probability recursion; all finite horizons and their real supremum |
| Theorem 6.1: oracle admissibility | `low_oracle_admissible`, `high_oracle_admissible` | Full reflected null triangle, not arbitrary empirical distributions |
| Theorem 6.1: optimal expected log factor | `low_oracle_optimal`, `high_oracle_optimal`, `null_growth_nonpositive` | Positive law/factors; no use of `log(0)` for an outcome with positive mass |
| Proposition 6.2: strict activity gain | `boundary_gain`, `boundary_sign_bound` | Explicit closed-model witness and sign-factor upper bound |
| Proposition 7.1: projection safeguard | `scaled_alternative` and oracle feasibility lemmas | Algebraic safeguards used by software; no program-refinement claim |

## External background and supplementary software mathematics

These are explained in the manuscript or software notes but are not claimed as Lean formalizations:

- Continuity from below identifies the supremum of finite hitting probabilities with an infinite-event probability.
- A finite union bound gives the `2 Q / alpha` simultaneous threshold. Graph-level quartet restriction/compatibility and reconstruction are not formalized.
- The closed-family necessity result extends to strictly interior fidelities by continuity. No separate topology-specific limit theorem is formalized.
- The KL display rewrites the explicit oracle growth formula. Its generalized interpretation is not a separate target.
- Uniform integration of sign capital, the integer beta-integral/Pascal implementation, SLLN convergence, and Hoeffding detection bounds are supplementary analytic consequences. Exact finite checks independently verify the formula and updates; no Lean implementation or asymptotic probability theorem is claimed.
- No optimality among full-alignment tests, larger blocks, or richer substitution families is asserted.
