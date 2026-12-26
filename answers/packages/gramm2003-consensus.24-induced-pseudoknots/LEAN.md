# Lean formalization

[Proof.lean](lean/InducedPseudoknots/Proof.lean) proves soundness of feasible derivations on the actual fragment recurrence, including induced arcs, order, exact endpoint masks and the APS witness property. It also proves that every feasible global alignment supplies a banded monotone cut map and proves the cut-set and branch-count identities.

The manuscript proves completeness of the recurrence, parser recognition, backtracking and the time and space bounds. The executable check compares the recurrence with exhaustive matching on finite annotations.

Run `lake build` from `lean/` and `lake env lean scripts/Audit.lean` for the axiom audit. The [Comparator configuration](lean/palomar/InducedPseudoknots/comparator.json) names the verified declarations.
