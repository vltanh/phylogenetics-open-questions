# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/InfinitePrefix/comparator.json`

The parameter choice requires an integer r≥3 with r(1−γ)>2. The finite contraction and overlap inequalities supply the exponent comparison. The metric and asymptotic translations are separate.
