# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` and `lake env lean scripts/Audit.lean` in `lean/`. The [comparison configuration](lean/palomar/SparseConsensus/comparator.json) names the independent Challenge and Solution.

Lean verifies exact rational scores and traceback, the support bound under per-alignment cardinality limits, and equivalence to the numeric dense walk for arbitrary deterministic rational extensions with a zero stop. Monotone extensions give a greatest folded score. A uniform error at evaluated cells bounds the loss against exact weights. The binary64 interpretation, array operations, complexity and pipeline measurements are outside Lean.
