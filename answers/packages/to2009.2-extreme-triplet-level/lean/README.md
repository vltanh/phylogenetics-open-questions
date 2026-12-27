# ReflectiveLevel

[Reduction.lean](ReflectiveLevel/Reduction.lean) proves the Vertex Cover equivalence and polynomial-size certificate characterization for full rooted triplet profiles. [Rounding.lean](ReflectiveLevel/Rounding.lean) gives the approximation bounds and tests for mobile labels and zone access. [Results.lean](ReflectiveLevel/Results.lean) presents the restriction, factorization, normalization and separation theorems. [Search.lean](ReflectiveLevel/Search.lean) proves the exact finite tests and correctness of the run reduction on reflective inputs.

The [proof map](../docs/FORMALIZATION.md) connects the graph lemmas to the [paper](../docs/paper.pdf). Direct dependency differences from using general lemmas inside the proofs are listed in [route_differences.tsv](../docs/route_differences.tsv).

The [toolchain](lean-toolchain) and [Mathlib revision](lakefile.toml) are pinned. Run from this directory.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true ../checks/Examples.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

[Challenge](palomar/ReflectiveLevel/Challenge.lean) imports the shared definitions through [HardDefs.lean](ReflectiveLevel/HardDefs.lean). Its `sorry` placeholders specify the comparison statements. [Solution](palomar/ReflectiveLevel/Solution.lean) supplies proofs under the same names from the library. The interfaces compile separately. Run `lake build ReflectiveLevel ReflectiveLevel.Solution` for the proof side.

[Audit.lean](scripts/Audit.lean) imports all declarations from every proof module, the library root and Solution. It applies `collectAxioms` to each declaration, permits only `propext`, `Quot.sound` and `Classical.choice`, checks target coverage and writes proof dependencies to `.lake/route_deps.tsv`. The [signature checker](scripts/sync_targets.py) verifies the [target list](scripts/targets.json), proof interfaces, Comparator and audit coverage. The [metadata checker](scripts/update_metadata.py) uses PyYAML and reads statement numbers from the manuscript. See the [verification guide](../docs/VERIFICATION.md) for dependency and schema checks.
