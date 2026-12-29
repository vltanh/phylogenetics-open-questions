# Verification

Use the [pinned Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). From the package root with Python 3.12 or later, install the dependencies in a virtual environment and run the checks.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/check_package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
python3 -B checks/verify.py
python3 -B checks/verify_bound.py
python3 -B checks/verify_lean.py
python3 -B checks/bound.py checks/network.json
python3 -B checks/bound.py checks/gap.json
python3 -B checks/solver.py checks/example.json
```

The [statement generator](checks/generate_palomar.py) compares Challenge and Solution against the declarations listed in the [target map](checks/target-map.json). The [package checker](checks/check_package.py) verifies the metadata, theorem-free import closure of Challenge and proof coverage. The [audit](lean/scripts/Audit.lean) calls `collectAxioms` on library and Solution declarations and exports dependencies for [paper reference checks](checks/check_routes.py). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only Challenge has proof placeholders.

The [Comparator driver](checks/comparator.py) exports declarations from a trusted local build and checks the solution with the Lean kernel, NanoDa and verified Con-Ron. The configuration is [lean/palomar/SwitchingPruning/comparator.json](lean/palomar/SwitchingPruning/comparator.json). See the [verification record](docs/verification.md).

For the catalogue copy, run these checks before rebuilding the PDF with `tectonic docs/paper.tex`.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
sha256sum -c MANIFEST.sha256
```
