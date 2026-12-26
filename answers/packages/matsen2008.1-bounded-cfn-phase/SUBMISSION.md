# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/BoundedCFN/comparator.json`

The pendant range has 0<a<b<1 and the internal range 0<ℓ≤c<1. The boundary support argument concerns components of positive mixture weight.
