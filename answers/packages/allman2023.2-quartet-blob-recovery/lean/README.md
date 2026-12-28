# QuartetBlob

The [proof map](../docs/FORMALIZATION.md) specifies the input representation and theorem scope. The [paper](../docs/paper.pdf) gives the correspondence between semidirected networks and the polygon grammar.

## Build and audit

The [toolchain](lean-toolchain) and [Mathlib dependency](lakefile.toml) are pinned. Run the commands in this directory. Python 3 and PyYAML are needed for the metadata check.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

[Challenge](palomar/QuartetBlob/Challenge.lean) imports definitions and poses the comparison theorems using `sorry`. [Solution](palomar/QuartetBlob/Solution.lean) imports the proof library and supplies terms under the same names. The interfaces build separately. Use `lake build QuartetBlob QuartetBlob.Solution` to build only the proofs.

[Audit.lean](scripts/Audit.lean) imports the library and Solution with private declarations. It applies `collectAxioms` to each declaration, permitting only `propext`, `Quot.sound` and `Classical.choice`. The audit checks for missing targets and writes dependencies to `.lake/route_deps.tsv`.

The [signature checker](scripts/sync_targets.py) compares the library, audit and [target list](scripts/targets.json) with the interfaces, target modules and [Comparator configuration](palomar/QuartetBlob/comparator.json). The [metadata](palomar/QuartetBlob/formalization.yaml) records the manuscript locations in Comparator order.

To replay Comparator from a trusted build, install `leanexport`, Comparator and the external kernels `nanoda_bin` and `con-ron`, then run `python3 -B ../checks/comparator.py`. The [verification guide](../VERIFICATION.md) covers the archive and independent graph checks.
