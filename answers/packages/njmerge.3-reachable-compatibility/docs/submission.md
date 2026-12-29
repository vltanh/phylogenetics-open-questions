# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`, then run `python3 checks/comparator.py` from the package root. The [comparison configuration](../lean/palomar/ReachableNJ/comparator.json) lists the shared targets.

Lean proves the pairwise criterion, the incompatible five-label example, occurrence maps, strict integer metric forcing for typed schedules and the first incompatible update. The exact quartet rule has a split recurrence, a fixed-mate reduction and an admissibility criterion in terms of cherries. Every maximal legal history on a feasible nonempty active set reaches a single label and reconstructs a displaying tree. The paper assembles the schedule from the occurrence maps and supplies the complexity arguments and the encoding of larger binary trees. The Python implementation and practical performance are outside the formal model.
