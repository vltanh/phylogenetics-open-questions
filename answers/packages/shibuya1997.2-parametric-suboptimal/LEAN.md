# Lean scope

[Geometry](lean/ParametricAlignments/Geometry.lean) proves corner certification
on a convex hull, the finite-corner witness for an individual path, and the
affine halfspace description of a validity region. The proofs operate with a
finite cell cover and a representative form per cell. They use nonnegative
multipliers for the halfspace presentation.

[Routes](lean/ParametricAlignments/Routes.lean) proves additive path costs,
existence of an attainable suffix minimum when the suffix is reachable, the
exact finite prefix witness and its persistence under failed extension, the
through-edge and avoidance criteria for label queries, and the additive
departure count. A finite vertex rank bounds the length of graph walks.
The formal label queries use the whole set of allowable edges.

The rational vertex enumerator, boundedness checker, diagram construction
algorithm, and delay analysis are treated in the manuscript and Python
checks.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/ParametricAlignments/comparator.json
```

The extracted project uses Lean `v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The
[Comparator configuration](lean/palomar/ParametricAlignments/comparator.json)
uses `nanoda_bin` and verified `con-ron` on PATH in addition to Lean.
`Challenge` contains the statement stubs, and `Solution` imports the
complete proofs. The axiom audit permits `propext`, `Classical.choice`,
and `Quot.sound`.
