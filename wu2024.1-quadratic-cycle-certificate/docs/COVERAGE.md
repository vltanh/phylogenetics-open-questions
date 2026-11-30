# Exact paper-to-source coverage

All proof drafts use the explicit raw CF map from equations (2)–(3) of the
paper, with `path z i j` the literal finite product of path survivals.

| Paper content | Source declarations |
| --- | --- |
| Explicit CF map and adjacent contrasts | `hybridMap`, `treeMap`, `hybrid_sum`, `hybrid_left`, `hybrid_right`, `tree_sum`, `left_of_matches`, `right_of_matches`, `ell_of_matches`, `rho_of_matches`, `gap_of_matches` |
| Necessity of every quadratic equation | `quadratic_of_matches` |
| Necessity of inequalities and the anchored/collapsed disjunction | `endpoint_slack`, `bounds_of_matches`, `branch_of_matches`, `certificate_of_matches` |
| Interval propagation used in Theorem 1 | `left_extension`, `right_extension`, `matches_of_edge_factors` |
| Anchored construction | `anchor_gamma_domain`, `anchor_balance`, `recovered_law`, `recovered_matches`, `anchored_reconstruction` |
| Collapsed construction | `collapsed_reconstruction`, `complete_certificate` |
| Theorem 1, exact image equivalence | `realizable_iff_certificate` |
| Theorem 2, inverse and uniqueness | `gamma_inverse`, `edge_inverse`, `anchored_parameters_unique`, `pivot_independence` |
| Theorem 2, full collapsed fiber | `collapsed_fiber_necessary` together with `collapsed_reconstruction`, `collapsed_interval_nonempty`, `collapsed_two_distinct_parameters` |
| Proposition 3, positive normalized algebraic counterexample | `inequalities_are_essential`, `inadmissible_data_positive`; row normalization follows from `model_matches` and `quadratic_of_matches` |

The finite array theorem is slightly stronger in allowing n=0 (four-cycle);
the primary question and main scope are k=n+4>=5. Values of total functions
outside the stated index ranges are irrelevant; uniqueness only concerns
the observable edges 0..n+1. Each required raw quartet lies within those
ranges, and canonical contrast extraction uses actual raw CF entries.

## Explicit boundaries

- The standard NMSC-to-formula interpretation is explained and cited in the
  paper. The formal model is the displayed formula, not a new implementation
  of the continuous-time network coalescent or a graph-restriction engine.
- Degree at most two is read directly from the explicit equation expressions;
  this is not an `MvPolynomial` degree or ideal-generation formalization.
- The checker implements the same formulas, but no Python-to-Lean refinement
  is claimed. Its loop-count analysis is paper implementation analysis.
- The theorem concerns one sampled lineage per cycle vertex and a supplied
  hybrid location/cyclic order. It does not assert a whole-network merging
  algorithm, statistical calibration, or a complete complex vanishing ideal.
- Pendant and hybrid-edge lengths do not occur in the observation map and
  are not among the parameters claimed to be recovered.

No Lean compilation, kernel replay, runtime axiom audit, Comparator or NanoDa
execution has been performed. The Challenge/Solution statements and all
copied definitions/proofs are mechanically synchronized as source text.
