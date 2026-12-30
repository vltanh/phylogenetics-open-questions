# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain), the [Lake manifest](lean/lake-manifest.json) and Python 3 with [the schema dependencies](checks/requirements.txt). Run the following commands in the package directory.

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
(cd lean && lake build)
python3 -B checks/verify.py
python3 -B checks/solve.py --snapshot
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The [Challenge](lean/palomar/HaplotypeCuts/Challenge.lean) imports shared definitions. Its placeholders mark the targets of the [Comparator configuration](lean/palomar/HaplotypeCuts/comparator.json). The [Solution](lean/palomar/HaplotypeCuts/Solution.lean) invokes the library proofs. The [audit](lean/scripts/Audit.lean) follows declaration dependencies through the library and Solution. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The Comparator driver checks fresh exports in Lean, verified Con-Ron and NanoDa. The route check reads the audit output and compares it with the proof references and [statement map](docs/theorem-map.tsv).

[Certificate checks](checks/verify.py) test resolution graphs, cut ranks and matching witnesses. The [solver comparison](checks/solve.py) calls the Lean programs through [RunGreedy](lean/scripts/RunGreedy.lean). It compares against all binary haplotype families on small inputs, direct enumeration of row phasings and a cycle family with a known optimum. The comparison verifies coverage, the mixed PH inequality, the four-gamete test, exact MPPH cost and rejection. The PDF snapshot uses Poppler's `pdftotext`. To typeset the manuscript, run `tectonic docs/paper.tex` in a separate copy.

The [source archive](palomar-source.zip) includes the paper, Lean sources, metadata and checkers. Its own checksum and the outer manifest are external. In the catalogue copy verify them with the following commands.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```
