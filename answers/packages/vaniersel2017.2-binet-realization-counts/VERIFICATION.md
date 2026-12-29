# Verification

Run from the package root. Use Python 3.10 or later with PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the dependencies.

```sh
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/verify.py --lean
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [independent tests](checks/verify.py) enumerate networks directly, extract pair restrictions from the directed graphs and compare exact counts with the [Lean table](checks/Tally.lean) and the optimized solver on every dense profile through four taxa. They traverse the sampling decisions with rational probabilities on those profiles and test longer weighted words against the root-cut recurrence.

The [generator](checks/generate_palomar.py) extracts the statement signatures and checks both exports. The [audit](lean/scripts/Audit.lean) applies `collectAxioms` across the proof library and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the Challenge contains proof placeholders. The [Comparator driver](checks/comparator.py) uses Lean exports and the Lean, NanoDa and verified con-ron kernels.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` on the catalogue copy before rebuilding the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
