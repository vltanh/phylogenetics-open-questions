# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

SparseTrace uses positive coordinates and a chain score in a rectangle. Equivalence and uniqueness concern the actual dense diagonal, up and left order. This preserves exact weighted consensus scores and the specified traceback. The runtime depends on supported matches and active columns, so dense inputs need not benefit.

## Argument

A rectangle optimum can be extended only through a strictly earlier row and column. Induction on the boundary walk proves the first endpoint rule. Applying it recursively on the smaller rectangle recovers the full trace.

The [kernel experiment](checks/REVIEW.md) compares the Rust implementations on identical aggregated weights. The Lean results use rational scores. The rounded recurrence argument in the manuscript assumes identical arithmetic, comparison and rounding semantics.
