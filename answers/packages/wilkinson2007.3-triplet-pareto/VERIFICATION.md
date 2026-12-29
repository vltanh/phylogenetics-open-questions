# Verification

Start in the package root. Use Python 3.10 or later with assertions enabled. Schema validation needs PyYAML and jsonschema. All numerical tests use only the standard library.

```sh
python3 -B checks/verify.py | cmp - checks/verification.json
python3 -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [toolchain](lean/lean-toolchain) pins Lean 4.37.0-rc1. The [Lake manifest](lean/lake-manifest.json) has no external packages. The finite tables are evaluated by kernel reduction. The [test output](checks/verification.json) records independent checks with clade sets, integer arithmetic and exhaustive contractions of the small examples.

## Proof integrity

The [metadata checker](checks/catalogue.py) uses the [schema](checks/palomar-v0.4.schema.json). It compares the exported names with the registered targets. The [wrapper check](checks/sync_palomar.py) reconstructs statements and Solution wrappers from the labelled theorems. The Challenge imports only definitions and certificate data. Its designated benchmark placeholders generate the expected `sorry` warnings. The Solution imports the proof library.

The [audit](lean/scripts/Audit.lean) imports the library and Solution with proof bodies visible. It checks all project declarations with `collectAxioms` and permits only `propext`, `Quot.sound` and `Classical.choice`. It records dependencies between numbered results in `lean/.lake/route_deps.tsv`. The [route check](checks/check_routes.py) compares those dependencies against the [paper references](docs/paper_routes.tsv), the [manuscript](docs/paper.tex) and the [target map](docs/theorem-map.tsv).

The [Comparator driver](checks/comparator.py) runs the audit, exports Challenge and Solution independently and replays the solution with Lean, NanoDa and verified Con-Ron. It uses the pinned toolchain's `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron`.

## Source archive

In the catalogue package, compare the archive with the supplied source and PDF before rebuilding the manuscript.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
```

The [archive](palomar-source.zip) omits the archive itself, the checksum, the catalogue manifest and build caches. After extraction run the proof and test commands above from the extracted root. The [paper](docs/paper.pdf) builds with `tectonic docs/paper.tex`. Its PDF metadata can depend on the build date.
