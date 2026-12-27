# Exact paper-to-source coverage

The singleton proofs use the explicit raw CF map from equations (2)–(3) of the
paper, with `path z i j` the literal finite product of path survivals.

| Paper content | Source declarations |
|---|---|
| Explicit CF map and adjacent contrasts | `hybridMap`, `treeMap`, `hybrid_sum`, `hybrid_left`, `hybrid_right`, `tree_sum`, `left_of_matches`, `right_of_matches`, `ell_of_matches`, `rho_of_matches`, `gap_of_matches` |
| Necessity of every quadratic equation | `quadratic_of_matches` |
| Necessity of inequalities and the anchored/collapsed disjunction | `endpoint_slack`, `bounds_of_matches`, `branch_of_matches`, `certificate_of_matches` |
| Interval propagation used in Theorem 1 | `left_extension`, `right_extension`, `matches_of_edge_factors` |
| Anchored construction | `anchor_gamma_domain`, `anchor_balance`, `recovered_law`, `recovered_matches`, `anchored_reconstruction` |
| Collapsed construction | `collapsed_reconstruction`, `complete_certificate` |
| Theorem 1, exact image equivalence | `realizable_iff_certificate` |
| Theorem 2, inverse and uniqueness | `gamma_inverse`, `edge_inverse`, `anchored_parameters_unique`, `pivot_independence` |
| Theorem 2, full collapsed fiber | `collapsed_fiber_necessary` together with `collapsed_reconstruction`, `collapsed_interval_nonempty`, `collapsed_two_distinct_parameters` |
| Proposition 3, positive normalized algebraic counterexample | `inequalities_are_essential`, `inadmissible_data_positive`. Row normalization follows from `model_matches` and `quadratic_of_matches` |
| Theorem 4, independent parental choices | `two_hybrid_formula`, `mixed_factor`, `shared_stem` and `incoming_arcs` |
| Theorem 5, coefficient matrix | `Rule.value`, `Rule.form`, `column`, `rowSet`, `rule_polynomial` and `invariant_kernel` |

Lean proves the complete singleton image and fibre theorems, the paired contrast and incoming-edge inverses, and the coefficient kernel criterion for arbitrary finite first-event and parental-choice rules. The rules use explicit probabilities and a common variable for each parameter. Assigning those rules to a network uses the cited coalescent model and quartet restriction. The graph traversal, Python implementation and runtime analysis are outside Lean.

The singleton array results permit n = 0. Parameters outside the stated path indices are irrelevant.
