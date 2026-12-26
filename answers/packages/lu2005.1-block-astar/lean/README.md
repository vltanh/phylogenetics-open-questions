# BlockAStar

[Definitions](BlockAStar/Defs.lean) and [proofs](BlockAStar/Results.lean)
cover the corridor splice, affine projection and band resets, and the
width and potential inequalities. The [theorem map](docs/FORMAL_SCOPE.md)
in the standalone archive gives the source correspondence.

The toolchain pins Lean and all Mathlib package revisions. Run
`lake build` and `lake env lean scripts/Audit.lean` from the
Lean project root. [Comparator configuration](palomar/BlockAStar/comparator.json).
