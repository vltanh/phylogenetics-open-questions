# Proof map

Lean checks the path and shift implications under the stated transfer hypotheses, the small-cone obstruction on explicit fork tables, the attaining topology's exact row conditions, signed constraints and depth-subset bounds. The network interpretation, use of published path lemmas, vertex count after pair restriction, extension by pendant leaves and search completeness are manuscript arguments. The companion construction verifies the full graph counterexample.

[The paper](paper.pdf) uses a cone rooted strictly below the original root. [The companion graph proof](https://github.com/vltanh/phylogenetics-open-questions/blob/9718f18360344e29244d8cf3b94a25ce0728b6eb/answers/packages/pardi2015.1-two-taxon-reduction/lean/NelpPairs/Counterexample.lean) checks the mixed pair and the integer example against the full display definitions.

| Declaration in `StemShiftChallenge` | Manuscript or source |
|---|---|
| `openCase` | Section 1, open separation |
| `children` | Section 2, child and length correspondence |
| `fixed` | Section 2, child and length correspondence |
| `rows` | Section 2, child and length correspondence |
| `recurs` | Section 4, recurrence |
| `descent` | Section 3, descent |
| `repetition` | Section 4, recurrence |
| `rigid` | Sections 3 and 4, descent by exclusion of recurrence |
| `test` | Section 4, row tests |
| `endpoints` | Section 3, translating keys |
| `stem` | Section 3, root construction |
| `assemble` | Section 3, connectivity and collision |
| `overlap` | Section 3, connectivity and collision |
| `collision` | Section 3, connectivity and collision |
| `relations` | Section 4, repeated forks and independent constraints |
| `independent` | Section 4, repeated forks and independent constraints |
| `extreme` | Section 4, repeated forks and independent constraints |
| `descendant` | Section 4, recurrence |
| `singleRow` | Section 4, repeated forks and independent constraints |
| `sameDepths` | Section 7, depth subsets and bounds |
| `multiplicity` | Section 7, depth subsets and bounds |
| `occurrences` | Section 7, depth subsets and bounds |
| `shortBound` | Section 7, depth subsets and bounds |
| `smallCone` | Section 5, lem:small |
| `exactFactor` | Section 6, thm:exact |
| `forkFactor` | Section 6, thm:exact, fork rows |
| `leafFactor` | Section 6, thm:exact, singleton rows |

## Lower bound

[ConeDefs.lean](../lean/StemShift/ConeDefs.lean) uses the length sets A, B and J of Section 5. Fields X, Y denote the direct lengths L, R at t. Fields U, V are the direct lengths at u. A root fork uses a direct arm at t, a fork at t uses at most one arm through u, and a fork at u has direct arms. These alternatives define `Cone.row`. The predicate `Cone.separated` uses disjoint path-length sets across the first children and uniqueness of the incoming length at t for equal totals. NELP implies each condition.

[Sharp.lean](../lean/StemShift/Sharp.lean) applies `recurs` to force direct arms. The row of those arms is A, so factoring it would give a pair of first lengths whose difference is the shift. An offset suffix path then contradicts separation.

## Realization

[RowDefs.lean](../lean/StemShift/RowDefs.lean) gives the fork rows of Section 6. The variable `e` supplies all lengths in the order of the table. [Lengths.lean](../lean/StemShift/Lengths.lean) applies recurrence to the root fork and the row at u. This determines the unique nontrivial factor and all required length equalities. The converse uses the explicit residual table `base`. The singleton identity uses the equality of terminal lengths for each taxon.

## Verification

The [audit](../lean/scripts/Audit.lean) checks the library and Solution with `collectAxioms` and records theorem dependencies. Only propositional extensionality, classical choice and quotient soundness are allowed. The [reference check](../checks/check_routes.py) compares the numbered proof citations to that dependency table. [Comparator](../checks/comparator.py) checks separate exports with Lean, NanoDa and verified con-ron. The independent [Challenge](../lean/palomar/StemShift/Challenge.lean) contains statement placeholders.
