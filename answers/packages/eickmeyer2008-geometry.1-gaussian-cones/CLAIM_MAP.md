# Scope of the Lean proofs

| Mathematical step | Lean coverage |
| --- | --- |
| Neighbor-joining comparisons | `qScore_apply` and `reduce_apply` verify the linear stage formulas. `four_taxon_complement_tie` gives the permanent tie between complementary pairs. |
| Exact deterministic cells | `choiceCell_exists_unique` and `choiceCell_pairwiseDisjoint` prove unique selection by the weak and strict conditions. `choiceCell_measurable` proves measurability. |
| Topology event and history sum | `event_measurable` and `event_exists_unique` give the output partition of a finite decision tree of pulled-back score forms. `history_probability` proves the exact recursion summing terminal history masses. The manuscript identifies the decision tree by composing the stage reductions, and the checker compares it with direct NJ on rational inputs. |
| Gaussian ties | `gaussian_distinct_score_tie_null` proves a zero mass for each equality of distinct forms under a positive-definite multivariate Gaussian. `gaussian_strict_to_weak` proves almost-everywhere equality of the cells after weakening the strict comparisons whose earlier score forms differ. |
| Numerical integration | The published example evaluates the Gaussian probabilities numerically. The Lean proofs give the exact probability decomposition. |
