# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/SteinerTopology/comparator.json`

The Lean statements use actual leaf occurrences, arbitrary reference labels and a fixed exact median selector in a pseudometric space. Theorem 4.2 and Corollary 4.3 impose no degree cap. They give admissible witnesses, the weighted cost bound and a factor strictly below two for each finite tree. The star obstruction is a separate cited theorem.
