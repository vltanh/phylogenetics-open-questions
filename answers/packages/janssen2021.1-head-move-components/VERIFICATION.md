# Verification

Run from the package root. Use Python 3.10 or later with PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the dependencies.

```sh
python3 -B checks/verify.py 2 3 4 5
python3 -B checks/literal.py
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [component check](checks/verify.py) enumerates literal networks and admissible head moves through five taxa. It tests symmetry, coordinate neighbors, the exterior classifier and every normalization trace. The [surgery check](checks/literal.py) tests the radius, local rewiring and a forbidden swap at the cycle top.

The [package check](checks/check_package.py) compares the statement headers, the source map and the exported targets. The [audit](lean/scripts/Audit.lean) applies `collectAxioms` across the proof library and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the Challenge contains proof placeholders. The [Comparator driver](checks/comparator.py) uses Lean exports and the Lean, NanoDa and verified con-ron kernels.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` on the catalogue copy before rebuilding the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
