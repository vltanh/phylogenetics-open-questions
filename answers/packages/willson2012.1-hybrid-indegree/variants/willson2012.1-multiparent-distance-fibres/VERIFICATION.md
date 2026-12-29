# Verification

Run from the package root with Python 3.10 or later, PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the proof environment.

```sh
python3 -B checks/verify.py
python3 -B checks/verify_attachment.py
python3 -B infer_attachment.py checks/example.json
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [star checks](checks/verify.py) compare the inverse and parameter transfers with exact path distances. The [attachment checks](checks/verify_attachment.py) construct non-star trees, vary the witness placements and exercise zero-length stars. They verify the recovered scaffold, the full witness matrix and alternative laws independently of the solver's inequalities.

The [generator](checks/generate_palomar.py) checks the signatures in Challenge and Solution against the proof sources. The [audit](lean/scripts/Audit.lean) checks the library and Solution with `collectAxioms` and records proof dependencies for the [reference check](checks/check_routes.py). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only Challenge has proof placeholders. The [Comparator driver](checks/comparator.py) exports declarations with `leanexport` and runs the Lean kernel, NanoDa and verified con-ron.

On the catalogue copy run `python3 -B checks/build_archive.py --check`, `sha256sum -c palomar-source.zip.sha256` and `sha256sum -c MANIFEST.sha256` before regenerating the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
