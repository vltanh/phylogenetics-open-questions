# Verification

Run the following from the package root. The finite examples use the Python 3.10 standard library or later. Metadata validation also uses PyYAML and jsonschema.

```sh
python -B checks/verify.py
python -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
tectonic docs/paper.tex
```

The [toolchain](lean/lean-toolchain), [Lake configuration](lean/lakefile.toml) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and its dependencies. The [metadata checker](checks/catalogue.py) validates the [schema](checks/palomar-v0.4.schema.json) and checks the [Challenge and Solution exports](checks/sync_palomar.py) against their project theorems. The benchmark proof holes are confined to Challenge.

The [audit](lean/scripts/Audit.lean) imports all library and Solution modules with proof bodies visible. It calls `collectAxioms` on every local declaration. Only `propext`, `Quot.sound` and `Classical.choice` are permitted. It writes the direct dependencies of labelled results to `lean/.lake/route_deps.tsv`. The [reference checker](checks/check_routes.py) compares this file with [paper references](docs/paper_routes.tsv) and the numbered proofs in [the manuscript](docs/paper.tex).

The [Comparator driver](checks/comparator.py) requires `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` from the pinned Lean distribution. It exports the modules independently and requests rechecking by Lean, NanoDa and verified Con-Ron. [The scope report](docs/REPORT.md) distinguishes the finite proofs, executable tests and complexity arguments.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` in the catalogue package to compare the manuscript and sources against the archive.
