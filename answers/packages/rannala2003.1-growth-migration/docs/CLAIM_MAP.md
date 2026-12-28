# Paper and Lean statements

| Result | Lean proof |
| --- | --- |
| Integrated exponential hazard, inverse clock and exhaustion of a decreasing hazard | [Core.lean](../lean/GrowthMigration/Core.lean) |
| Gamma density update from total event counts and exposures and pointwise prior-refresh balance | Core.lean |
| Posterior normalization, stationarity and minorization for the independence refresh | [Refresh.lean](../lean/GrowthMigration/Refresh.lean) |
| Stationarity, minorization and iterated total variation for the mixture with a supplied stationary local kernel | Refresh.lean |

The manuscript constructs the marked history law on dated species trees, derives the genealogy density, and proves that its concrete parameter and history updates preserve the posterior. The Lean proof takes that prior law, likelihood and stationary local transition as inputs.

Run `lake build` from `lean/` and `lake env lean scripts/Audit.lean` for the axiom audit. The [Comparator configuration](../lean/palomar/GrowthMigration/comparator.json) lists the registered declarations.
