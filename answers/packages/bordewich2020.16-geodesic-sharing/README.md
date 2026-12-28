# Sharing shortest paths in optimal realizations of split metrics

Partial result for [Moulton’s tight-span question](../../../questions/bordewich2020.16.json). See the [paper](docs/paper.pdf) and [TeX source](docs/paper.tex).

Interaction components of indecomposable distances separate optimal realization costs. The tight-span skeleton attains the optimum for components with at most two demands, a common terminal, or a triangle partition where no cut crosses three pairwise interacting demands. In the triangle case the optimum is half the sum of the required distances. For the octahedral gate metric it is three times the sum of the split weights.

The general question remains open. The [decomposition](lean/GeodesicSharing/Glue.lean) and [bounded attainment](lean/GeodesicSharing/Minimum.lean) hold for arbitrary finite metrics. The [two-demand formula](lean/GeodesicSharing/Pairing.lean), [rooted hierarchy](lean/GeodesicSharing/Rooted.lean) and [triangle construction](lean/GeodesicSharing/Triangle.lean) use weakly compatible splits.

In the [octahedral example](lean/GeodesicSharing/Octahedron.lean) all swaps belong to a single interaction component with no common terminal. The triangles through each fixed index partition the swaps. Their median spokes realize the metric inside the rhombic dodecahedron.

## Verification

Lean proves cost decomposition, bounded attainment, distances between surviving corners, the pair and hierarchy formulas, the cut lower bound, the triangle criterion and its application to the octahedral gates. The paper identifies the coordinate graph with the polyhedral skeleton, evaluates the gate distance sum and gives the algorithmic bounds.

Run from the package directory with Python 3 and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [verification report](docs/REPORT.md) describes the proof boundaries and finite checks. The [comparison configuration](lean/palomar/GeodesicSharing/comparator.json) and [statement map](lean/palomar/GeodesicSharing/formalization.yaml) identify the targets.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
