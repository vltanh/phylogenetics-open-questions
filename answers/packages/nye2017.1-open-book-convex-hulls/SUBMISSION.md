# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/OpenBookHull/comparator.json`

The affine stabilization theorem requires nonempty walk-value sets and the explicit seed absorption hypotheses. Verifying them from the triangle-free link, origin preprocessing and the geometric skeleton theorem belongs to the paper.
