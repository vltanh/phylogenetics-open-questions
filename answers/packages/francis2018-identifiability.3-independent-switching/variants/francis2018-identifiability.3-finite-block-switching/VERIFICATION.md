# Verification

Use the [pinned Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). Run the commands below at the package root. The graph and manuscript checks use the Python standard library. Metadata checks require the packages in [requirements.txt](checks/requirements.txt).

```sh
python3 -B checks/verify.py
python3 -B checks/verify_rates.py
python3 -B checks/verify_networks.py
python3 -B checks/recover.py checks/example.json
python3 -B checks/rates.py checks/rate_example.json
python3 -m pip install -r checks/requirements.txt
python3 -B checks/check_package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [statement generator](checks/generate_palomar.py) reads the [target map](checks/target-map.json) and extracts each statement from its proof file. [Challenge](lean/palomar/IndependentSwitching/Challenge.lean) contains the target placeholders and copies the theorem-free model from [Defs](lean/IndependentSwitching/Defs.lean) into a standalone statement file whose only imports are from Mathlib. [Solution](lean/palomar/IndependentSwitching/Solution.lean) imports the proof library and applies each corresponding theorem under the exported namespace. The [metadata checker](checks/check_package.py) verifies the standalone model, target coverage and schema.

The [declaration audit](lean/scripts/Audit.lean) inspects all library and Solution declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [axiom report](docs/axiom-audit.txt) lists the dependencies of individual targets. The audit also exports the theorem dependencies used by the [route check](checks/check_routes.py) against the [paper references](docs/paper_routes.tsv). The [Comparator driver](checks/comparator.py) uses fresh exports from the local build with [this configuration](lean/palomar/IndependentSwitching/comparator.json), activating verified Con-Ron, NanoDa and the Lean kernel.

See [the graph and probability tests](checks/VERIFICATION.md) for the exact input conventions. From the catalogue package, check the distributed bytes before rebuilding the PDF with `tectonic docs/paper.tex`. The source archive contains the Lean project and the manuscript. The manifest and archive checksums are distributed alongside it.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
sha256sum -c MANIFEST.sha256
```
