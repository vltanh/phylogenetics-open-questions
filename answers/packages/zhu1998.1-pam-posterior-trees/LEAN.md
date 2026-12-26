# Lean scope

[Risk](lean/PamPosteriorTrees/Risk.lean) proves separable expected
absolute loss, its finite affine epigraph, and attainment by nonnegative
branch lengths in a compact box. [Quartet](lean/PamPosteriorTrees/Quartet.lean)
proves the quartet characterization with zero-length edges and
[Intervals](lean/PamPosteriorTrees/Intervals.lean) proves attainment of both
split-probability bounds whenever a coherent law exists.

[Lift](lean/PamPosteriorTrees/Lift.lean) proves the reduction in both
directions. Conditioned block laws realize the reduced sum law while
preserving all coordinate marginals and split probabilities. The
support-wide triangle condition adds coherence to the lifted law.
[Examples](lean/PamPosteriorTrees/Examples.lean) establishes the
resolved decision with star posterior means.
[Reversal](lean/PamPosteriorTrees/Reversal.lean) establishes the two
coherent couplings with equal marginals and reversed split modes.
The exact interval endpoints in that example, the topology search and
floating-point optimizer are treated in the manuscript and checks.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/PamPosteriorTrees/comparator.json
```

The project uses Lean `v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
[Comparator](lean/palomar/PamPosteriorTrees/comparator.json) uses
`nanoda_bin` and verified `con-ron` on PATH in addition to Lean.
`Challenge` contains the statement stubs, and `Solution` imports
the proofs. The permitted axioms are `propext`, `Classical.choice`
and `Quot.sound`.
