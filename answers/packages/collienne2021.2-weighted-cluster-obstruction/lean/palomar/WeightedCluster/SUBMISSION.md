# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/WeightedCluster/comparator.json`

Lean verifies the ranked clade constructions, both walks, the universal count bounds, both attained minima and the strict threshold. The graph interpretation uses the binary hierarchy correspondence.
