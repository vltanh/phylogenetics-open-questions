# Verification

Run from the package root with Python 3.10 or later, PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the proof environment.

```sh
python3 -B checks/verify.py
python3 -B checks/check_width.py
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [family checks](checks/verify.py) test reachability, degrees, tree-childness, times, leaf counts, galls and branch sets. The [width checks](checks/check_width.py) enumerate small topologically ordered binary networks. They compare simple paths with the descendant cut test and minimize elimination width over all choices of the next vertex, removing vertices of degree at most one immediately when available. The same elimination procedure checks the unrestricted indegree construction.

The [generator](checks/generate_palomar.py) checks the signatures in Challenge and Solution against the proof sources. The [audit](lean/scripts/Audit.lean) checks the library and Solution with `collectAxioms` and records proof dependencies for the [reference check](checks/check_routes.py). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only Challenge has proof placeholders. The [Comparator driver](checks/comparator.py) exports declarations with `leanexport` and runs the Lean kernel, NanoDa and verified con-ron.

On the catalogue copy run `python3 -B checks/build_archive.py --check`, `sha256sum -c palomar-source.zip.sha256` and `sha256sum -c MANIFEST.sha256` before regenerating the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
