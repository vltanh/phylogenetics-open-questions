# Verification

From the package root run the commands below. The mathematical checks require Python 3.10 or later. The metadata schema check also uses PyYAML and jsonschema.

```sh
python -B checks/verify.py
python -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
tectonic docs/paper.tex
```

[The toolchain](lean/lean-toolchain), [Lake file](lean/lakefile.toml) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and its dependencies. The [metadata checker](checks/catalogue.py) validates target order, synchronization of the [wrappers](checks/sync_palomar.py) and the [schema](checks/palomar-v0.4.schema.json). The [audit](lean/scripts/Audit.lean) imports proof bodies and runs `collectAxioms` over all library and Solution declarations. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. Only the Challenge contains benchmark proof holes.

[The proof reference check](checks/check_routes.py) compares [numbered TeX proofs](docs/paper.tex) to the recorded [reference list](docs/paper_routes.tsv) and the Lean dependencies in `lean/.lake/route_deps.tsv`. The [Comparator driver](checks/comparator.py) requires `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` from the pinned toolchain. It exports Challenge and Solution separately, then checks with Lean, NanoDa and verified Con-Ron.

The [executable checks](checks/verify.py) run [basis, graph and calibration tests](code/check.py). The tests include an independent active-face search for the nonnegative least-squares optimum, exact dual inequalities, exhaustive perturbations of quartets, interval coverage, a noncircular metric and both misordered tree examples. The [check report](docs/REPORT.md) describes how numerical inputs are handled.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` in the catalogue package to compare the archive with the manuscript, executable checks and proof sources. Reproduce the archive with `python3 -B checks/build_archive.py`.
