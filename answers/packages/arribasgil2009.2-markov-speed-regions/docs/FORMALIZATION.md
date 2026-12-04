# Formalization status

| Paper | Declaration | Proof still needed |
| --- | --- | --- |
| Theorem 1 | `visits_unique` | Construct and prove uniqueness of the transient fast-block visit row. |
| Theorem 1 | `stationary_region` | Sum the exit flow and use stationarity of the regional chain. |
| Section 2 | `compressed_grid` | Separate local fragment arrivals and outer anchor arrivals, then induct over predecessor cells. |
| Theorem 2 | `distinct_speed_rank` | Prove the rank-one symmetric representation and cyclicity of the weighted Vandermonde basis. |
| Theorem 2 | `minimum_speed_states` | Factor the Hankel matrix of a competing hidden chain to bound its rank. |
| Theorem 2 | `resolvent_moment` | Derive the coefficient recurrence from the rank-one perturbation. |
| Theorem 2 | `recover_speeds` | Recover the annihilating polynomial and weights from the finite positive moment sequence. |

The finite regional model, exact column dynamics, compressed lattice and aligned Hankel data are defined in Lean. The limiting argument near zero insertion and the per-cell complexity calculation are in the manuscript. All seven Lean proof bodies are unfinished. Challenge and Solution share the definitions and targets. Lean elaboration and Comparator execution are deferred.
