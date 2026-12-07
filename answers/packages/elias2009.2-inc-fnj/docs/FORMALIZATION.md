# Formalization correspondence

The Lean interface represents a saturated distance as `none` and a topology by both sides of its nontrivial splits. `CorrectOn.fnjRadius` states the local FNJ radius guarantee. `CorrectOn.incRecovery` states constrained assembly correctness when the observed distances meet the radius and every constraint is the true restriction. These published subroutine results are explicit hypotheses of the composition theorems.

| Manuscript argument | Lean declarations in `IncFnj` |
| --- | --- |
| Local distances and the sum of squared clique sizes | `clique_fits`, `clique_square_bound` |
| Unrestricted-clique composition | `unrestricted_clique_recovery`, `smaller_threshold` |
| Projection to a connected short-distance graph and transfer to observed distances | `projected_threshold_connected`, `estimated_threshold_connected` |
| Positive correlation and the strict corrected-distance error | `jc_pair_error` |
| Two-sided concentration from independent mismatch indicators | `jc_mismatch_correlation_tail` |
| Unordered-pair union bound and explicit sample budget | `jc_uniform_correlation_event`, `jc_budget_tail` |
| Deterministic recovery on the correlation event | `recovery_on_jc_correlation_event` |

The concentration theorem takes the pair mismatch expectation under JC4 as a hypothesis. It allows dependence between different leaf pairs. The manuscript derives the logarithmic nearest-leaf radius for binary trees, the resulting minimum-spanning-tree threshold, the insertion-edge projection, and the runtime bounds of the implementations. The Python tests compare projection against explicit grafts. Native checks compare the published C assembler with the Python implementation on finite additive fixtures.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. `palomar/IncFnj/comparator.json` lists the audited statements. The Solution uses `propext`, `Quot.sound`, and `Classical.choice`.
