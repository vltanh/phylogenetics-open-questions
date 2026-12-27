# Lean scope

| Manuscript | Lean declaration | Statement |
| --- | --- | --- |
| Theorem 1 | `visits_unique` | A finite stochastic boundary matrix with positive anchor exit from each subtype has a unique nonnegative visit row. |
| Theorem 1 | `stationary_region` | The visit row and stationary outer weights give unit exit flow and a normalized stationary column law. |
| Section 2 | `compressed_grid` | The separated arrival sums give the same finite lattice likelihood as dense transitions. |
| Theorem 2 | `hidden_state_bound` | A nonsingular success Hankel minor forces any finite realization to have at least its dimension in states. |
| Theorem 2 | `resolvent_moment` | The redraw chain satisfies the coefficient recurrence with the transformed atomic moments. |
| Theorem 2 | `transformed_rank` | Positive weights and distinct scaled speed nodes give a positive atomic Hankel determinant. |

The boundary and continuation probabilities are inputs to the Lean model. The manuscript derives them from TKF92, counts the arithmetic operations of the sparse implementation, proves positivity of the observable redraw minor, recovers the parameters, and gives the argument for small positive birth rates.
