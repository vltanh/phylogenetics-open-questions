# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/BalancedDeletion/comparator.json`

Lean checks the layout encoding, rate dependence, exit increments, forward equations and uniqueness for every initial layout, positivity of allowed rates, normalization and the isolated-history product for sets of deletion runs, including impossible positions and inert lengths. It also proves the single-site balance criterion and the smaller-ancestor failure formula. The paper interprets the finite states as sequences and uses the finite Markov chain correspondence.
