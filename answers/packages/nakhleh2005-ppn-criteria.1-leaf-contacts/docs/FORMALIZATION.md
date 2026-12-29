# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/LoanCriteria/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/LoanCriteria/Challenge.lean) imports definitions and the [Solution](../lean/palomar/LoanCriteria/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:restore` | [GridLower](../lean/LoanCriteria/GridLower.lean) | `history_normalization` |
| `lem:lower` | [GridLower](../lean/LoanCriteria/GridLower.lean) | `genetic_lower_bound` |
| `lem:continue` | [GridLower](../lean/LoanCriteria/GridLower.lean) | `optimum_exists` |
| `lem:continue` | [GridLower](../lean/LoanCriteria/GridLower.lean) | `optimal_continues` |
| `thm:join` | [GridUpper](../lean/LoanCriteria/GridUpper.lean) | `join_origins` |
| `thm:join` | [GridUpper](../lean/LoanCriteria/GridUpper.lean) | `exact_loan_optimum` |
| `lem:choices` | [Budget](../lean/LoanCriteria/Budget.lean) | `choices_exact` |
| `lem:choices` | [Budget](../lean/LoanCriteria/Budget.lean) | `compatible_iff` |
| `thm:product` | [Budget](../lean/LoanCriteria/Budget.lean) | `prune_covers` |
| `thm:product` | [Budget](../lean/LoanCriteria/Budget.lean) | `search_correct` |
| `thm:product` | [Budget](../lean/LoanCriteria/Budget.lean) | `contact_bound` |
| `thm:boundary` | [Budget](../lean/LoanCriteria/Budget.lean) | `fits_iff` |
| `thm:boundary` | [Frontier](../lean/LoanCriteria/Frontier.lean) | `boundary_test` |
| `thm:boundary` | [Frontier](../lean/LoanCriteria/Frontier.lean) | `exact_frontier` |
| `thm:boundary` | [Frontier](../lean/LoanCriteria/Frontier.lean) | `simultaneous_minima` |
| `thm:cap` | [Frontier](../lean/LoanCriteria/Frontier.lean) | `support_cap` |
| `lem:cherry` | [Bounds](../lean/LoanCriteria/Bounds.lean) | `cherry_obstruction` |
| `lem:envelope` | [Bounds](../lean/LoanCriteria/Bounds.lean) | `score_envelope` |
| `lem:envelope` | [Bounds](../lean/LoanCriteria/Bounds.lean) | `efficient_middle` |
| `lem:witness` | [Witnesses](../lean/LoanCriteria/Witnesses.lean) | `six_clock` |
| `lem:witness` | [Witnesses](../lean/LoanCriteria/Witnesses.lean) | `six_histories` |
| `lem:witness` | [Witnesses](../lean/LoanCriteria/Witnesses.lean) | `witness_realization` |
| `lem:witness` | [Witnesses](../lean/LoanCriteria/Witnesses.lean) | `witness_totals` |
| `thm:unsupported` | [Bounds](../lean/LoanCriteria/Bounds.lean) | `unsupported_network` |
| `thm:score` | [Terminal](../lean/LoanCriteria/Terminal.lean) | `colored_history_minimum` |
| `thm:conflict` | [Terminal](../lean/LoanCriteria/Terminal.lean) | `five_leaf_frontier` |
| `thm:conflict` | [Terminal](../lean/LoanCriteria/Terminal.lean) | `six_leaf_unique_two` |
| `thm:conflict` | [Terminal](../lean/LoanCriteria/Terminal.lean) | `six_leaf_three` |
| `thm:conflict` | [Terminal](../lean/LoanCriteria/Terminal.lean) | `five_floor` |
| `thm:conflict` | [Terminal](../lean/LoanCriteria/Terminal.lean) | `six_weighted_frontier` |

Lean covers normalization, the excess lower bound, its attainment on a common grid, finite support pruning, budget extraction, the support cap given a benchmark and trimming, the laminar cut obstruction, explicit parent maps and terminal score bounds. Graph interpretations, the finite enumeration of subdivision orders, small-tree minimality, the limit and running times are manuscript arguments.
