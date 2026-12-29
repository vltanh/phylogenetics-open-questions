# Verification

Use the package root for these commands. The executable checks require Python 3.10 or later. Schema validation uses PyYAML and jsonschema. Use Python with assertions enabled.

```sh
python3 -B checks/verify.py | cmp - checks/verification.json
python3 -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [toolchain](lean/lean-toolchain), [Lake file](lean/lakefile.toml) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and the remaining Lake dependencies. The [metadata checker](checks/catalogue.py) validates the [schema](checks/palomar-v0.4.schema.json) and compares the exported names with the registered targets. The [wrapper check](checks/sync_palomar.py) reconstructs the statements and Solution proofs from the labelled library results. Benchmark placeholders occur only in Challenge.

The [audit](lean/scripts/Audit.lean) imports the project and Solution with proof bodies visible. It checks all local declarations with `collectAxioms`, allowing only `propext`, `Quot.sound` and `Classical.choice`. It writes dependencies between numbered results to `lean/.lake/route_deps.tsv`. The [route check](checks/check_routes.py) compares these dependencies with the [paper references](docs/paper_routes.tsv) and the proofs in the [manuscript](docs/paper.tex).

The [Comparator driver](checks/comparator.py) exports Challenge and Solution separately. The pinned Lean distribution supplies `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron`. The local replay checks the solution with Lean, NanoDa and verified Con-Ron.

## Reference algorithms

The [Python code](checks/algorithms.py) orders pairs lexicographically on taxa indexed from zero. Each integer mask stores a tree request in bit zero, a forward reticulate request in bit one and a reverse request in bit two. For example, `(1, 2, 2)` on three taxa gives a tree pair followed by two forward arcs to the third taxon.

```sh
(cd checks && python3 -B - <<'PY'
from algorithms import sparse, dense, profile, value
masks = (1, 2, 2)
for plan in (sparse(3, masks), dense(3, masks, k=2)):
    print(profile(plan), value(masks, profile(plan)))
PY
)
```

The dense code enumerates exact solutions below the sample cutoff. Its template enumeration is practical only for small parameters. The [test suite](checks/verify.py) exercises the trial loop separately on directly specified sample sizes.

## Source archive

Run these checks in the catalogue package before rebuilding the PDF. The [archive](palomar-source.zip) omits its own checksum and the catalogue manifest. The checks compare the archive against the source tree and the shipped PDF.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
```

The [draft](docs/paper.pdf) builds with `tectonic docs/paper.tex`. Its PDF metadata can depend on the build date. See the [scope report](docs/REPORT.md) for the mathematical assumptions and the executable checks.
