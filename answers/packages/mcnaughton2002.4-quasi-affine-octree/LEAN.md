# Lean scope

[Suffix](lean/QuasiOctree/Suffix.lean) proves existence of an attaining alignment and the effect of a terminal coordinate. [Projection](lean/QuasiOctree/Projection.lean) proves the one-step bound both for ordinary projected moves and for deleted columns that reset the previous mask. [Bounds](lean/QuasiOctree/Bounds.lean) proves consistency, admissibility, dominance over pair bounds and preservation of complete path ordering under reweighting.

[Boundary](lean/QuasiOctree/Boundary.lean) verifies the two boundary examples. [Regeneration](lean/QuasiOctree/Regeneration.lean) proves shell coverage, the Bellman equations for exact suffix values, uniqueness from a shared shell and the quadratic surface sum.

The manuscript gives the search queue and eviction arguments and the space accounting for the concrete implementation. The Python checks exercise those algorithms on synthetic strings.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`. The [Comparator configuration](lean/palomar/QuasiOctree/comparator.json) selects the statement and proof exports.
