# Lean formalization

[Proof.lean](lean/UniformCutset/Proof.lean) proves the five-state channel spectrum, boundary moments, hidden replacement and unary moment identities, reset and erasure reductions, exact variance targets, and symmetric total-variation and data-processing bounds. It proves finite-view separation from the two-child gain hypothesis, with a uniform positive bound over all cutset views of the chosen period.

The manuscript proves the two-child gain, the branching-number formula in the infinite tree and the identification of cutsets with finite views. It combines the boundary reductions to obtain failure of uniform noise for the full model.

Run `lake build` in `lean/` and `lake env lean scripts/Audit.lean` for the axiom audit. The [Comparator configuration](lean/palomar/UniformCutset/comparator.json) names the verified declarations.
