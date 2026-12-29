# Verification record

## Verification completed

1. Checked the original parameterization: all nodes observed; one common binary transition matrix; uniform root factor; no row-sum relations. The model columns were derived from the actual root–child–leaf graph.
2. Reviewed the uniform arithmetic argument for all `m≥1` and `1≤q≤m`, including the complete fiber, coprimality, lower-degree move obstruction, original-variable transfer and state interchange.
3. Inspected pinned Mathlib sources for the multiset, finite-set and reflexive-transitive-closure APIs used in the draft. This was source inspection only.
4. Ran `python checks/verify.py`: 78 complete compressed fibers, 21 complete original-variable fibers, all predicted components and all `2m` distinct grades in the stated finite ranges. The largest enumerated original fiber had 397 monomials. Full output is in `checks/results.json`.
5. Ran `python lean/scripts/sync_challenge_defs.py --check`: the independent Challenge's definitions match `BroomToric/Defs.lean` byte for byte.
6. Ran `python lean/scripts/check_package.py`: all 23 target signatures agree verbatim between library, Challenge and Solution; Challenge imports only Mathlib; the copied project manifest has the correct project name and pinned Mathlib revision; no `sorry`, `admit` or new `axiom` declaration occurs outside Challenge after removing comments.
7. A second agent reviewed the main mathematical chain, the `n=3` boundary, full-variable collapse, disjoint obstruction grades, and the exact-degree generator count. No mathematical gap was found. At `n=3`, the two cubic grades are `(2,0,2,2)` and `(2,2,0,2)`; the coincident columns outside these faces do not affect either obstruction. The manuscript now states the raw state-complement involution explicitly. This cross-review was source and mathematical review only, without Lean compilation.

8. The pinned Lean build passed. The declaration audit found only `propext`, `Quot.sound`, and `Classical.choice`. Comparator replay verified all 23 targets in Lean and Nanoda.

## Exact formalization boundary

The four numbered theorems in the paper are fiber and move statements and are represented in the source draft. The additional two-point-fiber and model-consistency targets are included. No target assumes the fiber classification, small-move obstruction, or original-variable transfer as a hypothesis.

The toric-ideal consequence in the paper invokes Diaconis–Sturmfels's classical Markov-basis theorem and a written elementary multigrading argument. No polynomial-ideal statement or proof of this external correspondence is claimed to be formalized. Lean verifies the complete combinatorial argument, and the manuscript derives the algebraic consequence.
