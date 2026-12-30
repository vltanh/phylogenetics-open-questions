# Verification

Run from the package root. Install PyYAML, jsonschema and the [pinned graph library](requirements.txt) in a compatible Python environment. NetworkX 3.7 needs Python 3.12 or later and excludes Python 3.14.1. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the dependencies.

```sh
python3 -B checks/verify.py
python3 -B checks/review.py
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [classification checks](checks/verify.py) compare the criteria with plane embeddings and test the graph constructions. The [independent checks](checks/review.py) use circular orders, exact segment intersections and branch sets in binary refinements.

The [package check](checks/check_package.py) compares the statement signatures and the proof map. The [audit](lean/scripts/Audit.lean) applies `collectAxioms` across the proof library and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the Challenge contains proof placeholders. The [Comparator driver](checks/comparator.py) uses Lean exports and the Lean, NanoDa and verified con-ron kernels.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` on the catalogue copy before rebuilding the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
