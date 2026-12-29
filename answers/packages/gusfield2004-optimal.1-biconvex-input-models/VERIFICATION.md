# Verification

Run from the package root. Use Python 3.10 or later with PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the proof environment.

```sh
python3 -B checks/verify.py
python3 -B checks/verify_intervals.py
python3 -B checks/verify_access.py
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [entry tests](checks/verify.py) enumerate covers, orders and adaptive paths on small inputs. The [interval tests](checks/verify_intervals.py) compare the endpoint criterion and greedy sweep with exhaustive searches. They check matching and cover certificates and test the block successor structure against a direct scan. The [access tests](checks/verify_access.py) project binary sequences, induce the obstruction in the sorted lists, compare both sides of the staircase switch and enumerate permutations under an adaptive probe rule.

The [generator](checks/generate_palomar.py) checks the signatures in Challenge and Solution against the proof sources. The [audit](lean/scripts/Audit.lean) checks the library and Solution with `collectAxioms` and records proof dependencies for the [reference check](checks/check_routes.py). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only Challenge has proof placeholders. The [Comparator driver](checks/comparator.py) exports declarations with `leanexport` and runs the Lean kernel, NanoDa and verified con-ron.

On the catalogue copy run `python3 -B checks/build_archive.py --check`, `sha256sum -c palomar-source.zip.sha256` and `sha256sum -c MANIFEST.sha256` before regenerating the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
