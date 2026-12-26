# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/ThreeStateFitch/comparator.json`

Lean proves both bounds and the limit at low retention for the finite recursive tree law with constant retention. The rational contraction identity, trajectory from exact leaves and accuracy formula are part of the proofs. The observation about varying retention across levels is a manuscript consequence.
