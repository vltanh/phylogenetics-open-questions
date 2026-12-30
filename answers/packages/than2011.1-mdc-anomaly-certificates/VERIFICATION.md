# Verification

Use the [pinned Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). Run the commands below at the package root. Use Python 3.11 or later and install the verification dependencies in a virtual environment. The calculator and the exact arithmetic checks use the standard library. Comparator requires the executables from the pinned Lean release and the project dependencies.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/verify.py
python3 -B checks/zones.py
python3 -B anomaly.py examples/local.json --census --axis a b c d
python3 -B checks/check_package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [statement generator](checks/generate_palomar.py) reads the [target map](checks/target-map.json) and extracts each statement from its proof file. [Challenge](lean/palomar/MDCAnomaly/Challenge.lean) contains the target placeholders and copies the theorem-free model from [Defs](lean/MDCAnomaly/Defs.lean) into a standalone statement file whose only imports are from Mathlib. [Solution](lean/palomar/MDCAnomaly/Solution.lean) imports the proof library and applies each corresponding theorem under the exported namespace. The [metadata checker](checks/check_package.py) verifies the standalone model, target coverage and schema.

The [declaration audit](lean/scripts/Audit.lean) inspects all library and Solution declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [axiom report](docs/axiom-audit.txt) lists the dependencies of individual targets. The audit also exports the theorem dependencies used by the [route check](checks/check_routes.py) against the [paper references](docs/paper_routes.tsv). The [Comparator driver](checks/comparator.py) uses fresh exports from the local build with [this configuration](lean/palomar/MDCAnomaly/comparator.json), activating verified Con-Ron, NanoDa and the Lean kernel.

See [the independent calculations](checks/VERIFICATION.md) for the exact input conventions. From the catalogue package, check the distributed bytes before rebuilding the PDF with `tectonic docs/paper.tex`. The source archive contains the Lean project and the manuscript. The manifest and archive checksums are distributed alongside it.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
sha256sum -c MANIFEST.sha256
```
