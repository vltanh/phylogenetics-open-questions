# Lean scope

The proofs cover canonical ordered-shape updates, exact projected
affine costs after deletion of double gaps, and the affine form of
each lifted path cost. They also cover the minimum-suffix threshold
test, the tight-path characterization, invariance of the optimum set
within an open cell, and the exact finite breakpoint partition. The
departure fixtures give their exact counts and alignment costs.

The unrestricted ordered-Bell shape count, global optimality of the
four-row reference, explicit enumeration algorithm, and envelope
construction and time bound are manuscript results. The executable
checks exhaust the four-row reference example and compare shape counts
at small grid coordinates.

Run from the extracted archive's root or the package's `lean` directory.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/AffineSP/comparator.json
```

The project uses Lean `v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator uses Lean,
`nanoda_bin` and verified `con-ron`. `Challenge` contains the statement
stubs and `Solution` imports the proofs. The permitted axioms are
`propext`, `Classical.choice`, and `Quot.sound`.
