# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain), the [Lake manifest](lean/lake-manifest.json) and Python 3 with [the schema dependencies](checks/requirements.txt). Run the following commands in the package directory.

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
(cd lean && lake build)
python3 -B checks/verify.py
python3 -B checks/test_summary.py --lean
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The [Challenge](lean/palomar/SprtaAugmentation/Challenge.lean) imports shared definitions. Its placeholders mark the targets of the [Comparator configuration](lean/palomar/SprtaAugmentation/comparator.json). The [Solution](lean/palomar/SprtaAugmentation/Solution.lean) invokes the library proofs. The [audit](lean/scripts/Audit.lean) follows declaration dependencies through the library and Solution. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The Comparator driver checks fresh exports in Lean, verified Con-Ron and NanoDa. The route check reads the audit output and compares it with the proof references and [statement map](docs/theorem-map.tsv).

[Fixed-port checks](checks/verify.py) construct connected binary backbones, enumerate selected links and compare retained weight with exhaustive optimization. The [network tests](checks/test_summary.py) independently cut and reinsert branches. They check acyclicity, degrees, support paths, threshold direction, switching conflicts, simultaneous proposals, products of rooted triples and deep backbones. The [Lean fixture](lean/scripts/RunSummary.lean) emits the marked gate list, circuit readout and direct regraft of the synthetic MAPLE example. The comparison checks each against the Python output.

The PDF snapshot uses Poppler's `pdftotext`. To typeset the manuscript, run `tectonic docs/paper.tex` in a separate copy.

The [source archive](palomar-source.zip) includes the paper, Lean sources, metadata and checkers. Its own checksum and the outer manifest are external. In the catalogue copy verify them with the following commands.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```
