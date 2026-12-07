# Lean scope

The core proofs give the budget-state correspondence and walk-length
bound, Lagrangian consistency and admissibility under the stated
distance inequalities, the per-prefix threshold inequality, and
reduced-cost telescoping. With a certified affine cover, every qualifying
route has a checkpoint witness. The nonempty validity set is a closed
rational interval. The example gives the optimum envelope, isolated tie
and exact tariff interval.

The A* queue, sidetrack enumerator, envelope construction, interpolation
algorithm and time bounds are covered by the manuscript and exact Python
checks.

Run from the extracted archive's root or the package's `lean` directory.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/BudgetedRoutes/comparator.json
```

The toolchain is Lean `v4.37.0-rc1` with Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Comparator uses Lean,
`nanoda_bin` and verified `con-ron`. The `Challenge` module supplies
statement stubs, and `Solution` imports the proofs. The axiom audit
permits `propext`, `Classical.choice`, and `Quot.sound`.
