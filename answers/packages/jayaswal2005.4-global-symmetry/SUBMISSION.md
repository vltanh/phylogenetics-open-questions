# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/GlobalSymmetry/comparator.json`

The positive fixture varies a rational parameter 0<t<1. The global identity score is proportional to t², while the coordinate trap remains strictly locally optimal.
