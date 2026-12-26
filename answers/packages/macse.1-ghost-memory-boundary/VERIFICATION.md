# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The ghost rule deletes a projected column if either member is a ghost. Positive directional opening increments are needed to distinguish every pair of memory states. The interleaving optimum takes fixed input profiles.

A continuation first probes the differing pair and orientation, so other pairs cannot compensate for its opening cost. For ordinary histories the last update times constrain reachable comparisons. The recurrence proves a lower bound over merge scripts and constructs an attaining interleaving, including within-profile costs.

Use `lake build` in `lean/`. The [comparison settings](lean/palomar/GhostMemory/comparator.json) specify the Challenge and Solution.

## Exact executable checks

`python checks/verify.py` uses independent projected pair scores and literal merge enumeration. The final results in `checks/results.json` are:

| Check | Cases |
|---|---:|
| Projected-history scores | 20,440 |
| Private-state programs | 2,283 |
| Directional opening/quotient assignments | 1,728 |
| Ordinary reachable-state transitions | 1,319 |
| Profile instances | 2,324 |
| Enumerated candidate merges across those instances | 23,436 |
| Equal-window examples with nonempty columns | 101 |

All pass with exact integer arithmetic. Ordinary state counts for zero through four rows are 1, 1, 3, 13, and 75. The CLI example returns total cost 6 with traceback `DLLD`. The nonempty-window strengthening preserves the number of window cases; it changes the witnesses checked. Finite checks supplement the unrestricted proofs and are not a substitute for them. The Python implementation has not been formally refined into Lean.

## Static package checks

`python checks/static_audit.py` checks the following:

- The generated Solution and Challenge match the current source generator byte for byte.
- The proof library and Solution contain no proof admissions, added axiom declarations, unsafe declarations, `native_decide`, or `implemented_by` overrides after comments are removed.
- The Challenge alone contains 23 deliberate proof holes, one for each configured target; both standalone files import only Mathlib.
- The 23 metadata targets agree with the comparator configuration.
- `formalization.yaml` validates against the vendored official v0.4 schema from `mathlib-initiative/formalization.yaml`.
- Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The configured standard-axiom ceiling is not a reported result of executed dependency inspection. `lean/scripts/Audit.lean` is supplied for that later step.
