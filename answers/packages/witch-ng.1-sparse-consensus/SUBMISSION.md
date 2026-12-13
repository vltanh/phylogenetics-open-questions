# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/SparseConsensus/comparator.json`

SparseTrace uses positive coordinates and a chain score in a rectangle. Equivalence and uniqueness concern the actual dense diagonal, up and left order.
