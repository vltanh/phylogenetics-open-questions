# CuttableEncoding

The project proves the covered-core uniqueness result, the joint
quartet and weighted-distance collision, the unit-distance collision,
and reconstruction from normalized embedded and induced quarnet
data. The local placements force a forest on the competing side. The
[proof map](../docs/FORMALIZATION.md) specifies which data the
reconstruction assumes. The reduction from the full subdivision
display sets and the recursive deletion argument are in the [manuscript](../docs/paper.pdf).

## Check the development

Use the toolchain in [lean-toolchain](lean-toolchain) with the
[Mathlib revision](lakefile.toml) recorded in the manifest. From
the project root run the following commands. The metadata check
uses PyYAML. The signature check uses the Python standard library.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

[Challenge](palomar/CuttableEncoding/Challenge.lean) imports the
definitions and poses the comparison statements using `sorry`.
[Solution](palomar/CuttableEncoding/Solution.lean) imports the proof
library and supplies the matching terms. They have the same declaration
names and are built separately. To build only the proofs run
`lake build CuttableEncoding CuttableEncoding.Solution`.

[The audit](scripts/Audit.lean) imports all library modules and Solution,
including private declarations. It applies `collectAxioms` to each
declaration, allowing only `propext`, `Classical.choice` and `Quot.sound`.
It requires every comparison theorem and writes direct paper dependencies
to `.lake/route_deps.tsv`. [The signature check](scripts/sync_targets.py)
compares [the target list](scripts/targets.json) with the proofs, interfaces,
[Comparator configuration](palomar/CuttableEncoding/comparator.json) and
audit imports. [The metadata](palomar/CuttableEncoding/formalization.yaml)
records the manuscript location of each target.

A local Comparator installation with `leanexport`, `nanoda_bin` and
`con-ron` can replay the comparison from a trusted Lake build using
`python3 -B ../checks/comparator.py` in the full package. The standalone
source archive contains the Lean project. Its companion documents and
example programs are in the package archive.
