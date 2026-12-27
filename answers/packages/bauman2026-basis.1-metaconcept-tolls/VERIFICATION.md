# Verification

Run from this package directory with Python 3.10 or newer and the pinned Lean toolchain.

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
sha256sum -c palomar-source.sha256
```

The executable checks enumerate unordered binary shapes, calculate exact ranks, check padded-fork witnesses, compare integer flows with directly enumerated tree profiles, recover the expected profiles of fractional flows, and validate the coefficient conversions against linear systems. [Recorded output](checks/results.json)

The Lean model uses binary terms and symmetric daughter counts. Its proofs cover the telescoping potential, the fixed-size kernel, padded-fork unit contrasts, the quadratic Colless formula, the fixed-size intersection with unique coefficients and the small-size cases, the all-size intersection, and exact all-size equality with a single clade toll. The manuscript supplies the flow polytope and lattice realization, the rank and covariance results, and the implementation bounds. [Lean proofs](lean/MetaconceptTolls/Proofs.lean)

The comparator checks statement agreement and proof dependencies for the formal targets. [Comparator configuration](lean/palomar/MetaconceptTolls/comparator.json)
