# GeneratedTrees

The two library proofs concern the published six-vertex three-path cover rule and its local branching-factor certificate. Both targets passed local kernel replay. The full generated solver, including the proof that its entire rule collection is exhaustive, lies outside this package.

The standalone project pins the Lean toolchain and Mathlib manifest. Reproduce the proof checks with `lake build` and `lake env lake comparator --config=palomar/GeneratedTrees/comparator.json`. The project contains two deliberate Challenge placeholders.
