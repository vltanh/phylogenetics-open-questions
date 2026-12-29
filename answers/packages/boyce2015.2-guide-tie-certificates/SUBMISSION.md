# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/GuideTies/comparator.json`

Lean proves the guide criterion, the finite alignment obstruction, recovery of profiles by row restriction, the equivalence for all reachable ordered minima and the criterion for unequal alignments on distinct hierarchies. The search over partitions, optimal-path dynamic program and resource bounds are implementation arguments.
