# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/GreedyAnchors/comparator.json`

The formal reduction proves the copying prefix, independent-set simulation and explicit column witness. P-completeness also requires the external source problem and the reduction encoding argument.
