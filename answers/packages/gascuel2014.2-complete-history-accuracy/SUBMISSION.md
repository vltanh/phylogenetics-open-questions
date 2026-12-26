# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/CompleteHistory/comparator.json`

Lean proves optimality for actual binary assignments, uniform-prior randomized and edge bounds, the score enumeration and limiting laws. For arbitrary priors it proves the optimum, split formula, gain criterion, extremal product bounds and uniform error. For heterogeneous transitions Lean proves the error bound for the rounding operations. The pruning interpretation, event kernels, histogram algorithm and bit complexity are manuscript arguments.
