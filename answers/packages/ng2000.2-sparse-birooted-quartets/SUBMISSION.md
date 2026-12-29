# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain), the [Lake manifest](lean/lake-manifest.json) and Python 3.10 or newer with [the schema dependencies](checks/requirements.txt). Run the following commands in the package directory.

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
(cd lean && lake build)
python3 -B checks/tree_profiles.py
python3 -B checks/solve.py checks/example.json
python3 -B checks/solve.py checks/example.json --expand balanced --steps 10
python3 -B checks/solve.py checks/example.json --expand dense --steps 2
python3 -B checks/solve.py checks/example.json --expand anchor --steps 3
python3 -B checks/solve.py checks/example.json --expand ambient --steps 12
python3 -B checks/verify.py --lean
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The [Challenge](lean/palomar/SparseBirooted/Challenge.lean) imports shared definitions. Its placeholders mark the targets of the [Comparator configuration](lean/palomar/SparseBirooted/comparator.json). The [Solution](lean/palomar/SparseBirooted/Solution.lean) invokes the library proofs. The [audit](lean/scripts/Audit.lean) follows declaration dependencies through the library and Solution. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The Comparator driver checks fresh exports in Lean, verified Con-Ron and NanoDa. The route check reads the audit output and compares it with the proof references and [statement map](docs/theorem-map.tsv).

The [profile checker](checks/tree_profiles.py) compares attainable quartet resolutions before and after adding cherries. The [independent tests](checks/verify.py) verify unrooted trees by disjoint paths, test witness reconstruction, compare tree profiles before and after dense expansion, inspect the source gadgets and check the ordering constraints. The `--lean` option runs [Lean decision procedures and encoders](lean/scripts/RunQuartets.lean) on generated inputs for comparison. The [example](checks/example.json) exercises the [subset solver](checks/solve.py) with optional expansion.

The PDF snapshot uses Poppler's `pdftotext`. To typeset the manuscript, run `tectonic docs/paper.tex` in a separate copy.

The [source archive](palomar-source.zip) includes the paper, Lean sources, metadata and checkers. The checksum and manifest are external. In the catalogue copy verify them with the following commands.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```
