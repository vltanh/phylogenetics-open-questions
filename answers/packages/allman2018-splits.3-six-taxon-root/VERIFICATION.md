# Verification

Run from the package root. Use Python 3.10 or later with PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the dependencies.

```sh
python3 -B checks/verify.py
python3 -B checks/infer_root.py checks/example.json --epsilon 1/1000 > /dev/null
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [exact checks](checks/verify.py) require SymPy. They compare the forward history polynomials with the backward equations, enumerate compatible gene trees and test the level rule for the [pooled statistic](checks/infer_pooled.py).

The [generator](checks/generate_palomar.py) extracts the statement signatures and checks both exports. The [audit](lean/scripts/Audit.lean) applies `collectAxioms` across the proof library and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the Challenge contains proof placeholders. The [Comparator driver](checks/comparator.py) uses Lean exports and the Lean, NanoDa and verified con-ron kernels.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` on the catalogue copy before rebuilding the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
