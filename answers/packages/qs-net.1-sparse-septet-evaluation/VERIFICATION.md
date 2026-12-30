# Verification

Run from the package root. Use Python 3.10 or later with PyYAML and jsonschema. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the dependencies.

```sh
python3 -B checks/verify.py
python3 -B checks/verify_full.py
python3 -B checks/verify_blocks.py
python3 -B checks/check_package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
tectonic docs/paper.tex
```

The [septet tests](checks/verify.py) use literal permutations and exact rational weights. The [full-split tests](checks/verify_full.py) use a separate exhaustive formula. The [block tests](checks/verify_blocks.py) check coverage, cache ownership, grouped alignment counts, both orientations and zero lookups. To compare the coefficient rows with a local copy of the [pinned source](https://github.com/Tmyiri/QS-Net/blob/d121ba9cea8105caed4bd0836ec23f8347935646/cpp/MinSeptet.cpp), pass `--original-minseptet PATH` to the septet tests.

The [generator](checks/generate_palomar.py) extracts the statement signatures and checks both exports. The [audit](lean/scripts/Audit.lean) applies `collectAxioms` across the proof library and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the Challenge contains proof placeholders. The [Comparator driver](checks/comparator.py) uses Lean exports and the Lean, NanoDa and verified con-ron kernels.

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` on the catalogue copy before rebuilding the PDF. The [archive builder](checks/build_archive.py) packages the manuscript, proof sources and executable checks.
