# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/BetaRooting/comparator.json`

The decision targets use normalized nonnegative edge scores. Minimum-cardinality coverage requires the prefix to reach the target and the preceding prefix to fall short.
