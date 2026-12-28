# Lean coverage

The [normalized score proofs](../lean/NegativeComplexity/Main.lean) give the edge and vertex overlaps, the rigorous logarithm enclosure and equality of complexity under channel sign reversal for color-invariant trials. The [entropy proof](../lean/NegativeComplexity/Entropy.lean) covers the binary curvature contraction, including endpoint magnetizations. The [information proof](../lean/NegativeComplexity/Information.lean) derives the finite-boundary information inequality and geometric bound from the recursive broadcast law. The [explicit witness](../lean/NegativeComplexity/Witness.lean) combines the strict rational negativity bounds and the proved nonreconstruction statement.

The sixth-order argument for every branching degree and the color-invariant reconstruction implication via the published frustrated-kernel theorem are manuscript results. The executable checks verify the witness and selected instances of the skew coefficient expansion.

Run `lake build` and `lake env lean scripts/Audit.lean` in the Lean project. The Challenge supplies Comparator's statements, and the Solution imports the canonical proofs.
