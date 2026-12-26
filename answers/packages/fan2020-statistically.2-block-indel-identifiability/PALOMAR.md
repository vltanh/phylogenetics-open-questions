# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/BlockIndel/comparator.json`

The formal model assumes a stochastic transition function with the backward equation, composition and continuity conditions, finite local events and finitely supported initial differences. Existence of that chain is separate.
