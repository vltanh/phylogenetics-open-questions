# Verification

Run from the package root. Use Python 3.10 or later with PyYAML, jsonschema and the [scientific dependencies](checks/requirements.txt). The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the dependencies.

```sh
python3 -B checks/verify.py
python3 -B checks/structure.py --search < checks/network.json
python3 -B checks/structure.py < checks/network.json
python3 -B checks/evaluate.py checks/example.json
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [tests](checks/verify.py) compare the simultaneous walk against exhaustive switching pairs, integrate first-merger densities on common population intervals, interpolate inheritance slices and evaluate a reversible mixture by matrix exponentials and squared minors.

The [generator](checks/generate_palomar.py) extracts the statement signatures and checks both exports. The [audit](lean/scripts/Audit.lean) applies `collectAxioms` across the proof library and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the Challenge contains proof placeholders. The [Comparator driver](checks/comparator.py) uses Lean exports and the Lean, NanoDa and verified con-ron kernels.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` on the catalogue copy before rebuilding the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
