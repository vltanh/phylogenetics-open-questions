# Lean formalization

[Proof.lean](lean/KmerOverlap/Proof.lean) proves that the count-derived flow is the signed endpoint imbalance, that the retained counts together with the flow determine the full word counts at known length, and that the boundary-imbalance law determines the positive column law when each row has at least three possible contexts. It also proves positivity, normalization and uniform stationarity of the four-state Jukes-Cantor transition matrix.

The manuscript proves the anchored unit-block construction, contiguity, the Fourier local limit, the exact limiting testing distance, and the tree-level consequences. [Core.lean](lean/KmerOverlap/Core.lean) and [LimitDefs.lean](lean/KmerOverlap/LimitDefs.lean) give the finite count laws and the Gaussian comparison formula.

Run `lake build` from `lean/`, then `lake env lean scripts/Audit.lean` for the axiom audit. The [Comparator configuration](lean/palomar/KmerOverlap/comparator.json) names the declarations in the standalone comparison.
