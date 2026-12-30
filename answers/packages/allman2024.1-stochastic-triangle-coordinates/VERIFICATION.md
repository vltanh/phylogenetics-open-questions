# Verification

Run from the package root with Python 3.10 or later. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the proof environment.

```sh
python3 -m pip install -r checks/requirements.txt PyYAML jsonschema
python3 -B checks/test_recover.py
python3 -B checks/test_forest.py
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [local tests](checks/test_recover.py) check round trips, the isolated point and both endpoints of the disjoint interval, weak hybrid bounds, cyclic relabellings and invalid inputs. The [forest tests](checks/test_forest.py) independently evaluate the shape and edge projection of each decoded witness. They check the shared threshold, compare single-vertex cases with the local solver and reject malformed incidences.

The [generator](checks/generate_palomar.py) checks the signatures in Challenge and Solution against the proof sources. The [audit](lean/scripts/Audit.lean) checks the library and Solution with `collectAxioms` and records proof dependencies for the [reference check](checks/check_routes.py). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only Challenge has proof placeholders. The [Comparator driver](checks/comparator.py) exports declarations with `leanexport` and runs the Lean kernel, NanoDa and verified con-ron.

On the catalogue copy run `python3 -B checks/build_archive.py --check`, `sha256sum -c palomar-source.zip.sha256` and `sha256sum -c MANIFEST.sha256` before regenerating the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
