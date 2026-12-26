# Verification

Run `python checks/verify.py` from the package root. It compares min-cost-flow retention with exhaustive subsets on generated traces and direct weighted interval tests. It checks peak occupancy, the weighted misses and every observed table in replay. It compares exact rational scores against direct enumeration of ancestral and unobserved tip states and checks the grid capacity bound on small orders. [Recorded results](checks/results.json)

Run `python checks/benchmark.py --width 32` for the synthetic 64-tip example. The numerical counters are deterministic. It compares consecutive-column conditional table updates with the archived frontier replay on 1,024 distinct columns. Both likelihood sequences must agree exactly. The checked-in local run recorded 50,688 versus 5,056 table evaluations and 31 extra archive slots. Times are machine-dependent and do not count reading an alignment from disk. [Example timing record](checks/benchmark-example.json)

Build and audit the local formalization from the Lean package.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

| Manuscript step | Lean declaration |
| --- | --- |
| §2, overwrite delays the retention start | `BudgetedCache.overwrite_interval_is_shorter` |
| §2, consecutive lifetimes share a slot | `BudgetedCache.free_boundary_slot` |
| Theorem 1, peak occupancy on the finite horizon | `BudgetedCache.capacity_to_retain_all` |
| Theorem 1, accounting for saved work | `BudgetedCache.maximum_saving_minimizes_work` |
| §1, table equality under repeated projections | `BudgetedCache.repeated_projection_gives_same_table` |
| §3, Hamming lower bound for a transition | `BudgetedCache.grid_transition_forces_changes` |
| Theorem 2, the allowance for one active table | `BudgetedCache.active_exemption_costs_at_most_one` |
| §3, work given one evaluation per key | `BudgetedCache.grid_first_evaluation_work` |

The [axiom audit](lean/scripts/Audit.lean) uses only `propext`, `Classical.choice` and `Quot.sound`. The [Comparator](lean/palomar/BudgetedCache/comparator.json) exports are accepted by Lean, NanoDa and verified Con-Ron. The manuscript supplies compatible track coloring, min-cost-flow optimality and both sides of the exact grid capacity result.
