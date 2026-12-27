# Formal scope

| Paper | Lean declaration |
| --- | --- |
| Section 1 signed OLS fit | ols_fit_unique |
| Equation (2) via the corner score | nni_score_difference |
| Lemma 1 | shared_split_nni_worsens |
| Theorem 2 | degree_four_descent |
| Theorem 3 | additive_nni_trap |
| Proposition 4 | unrestricted_spr_escape |
| Theorem 5 | bounded_pruned_side_trap |

The draft defines OLS via least-squares residuals with unconstrained real branch weights and scores the sum of the minimizing weights. It defines trees through degree constraints and unique simple paths. The restriction outside the moved leaves is compared by induced quartets. The degree-four statement encodes the consensus condition through nonadjacent unshared edges and states existence of an improving move plus preservation of the condition. Finite termination and the individual score computations are given in the manuscript and checks.

All seven Lean proofs are placeholders. Elaboration, kernel checking and Comparator were deferred.
