# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain), the [Lake manifest](lean/lake-manifest.json) and Python 3.10 or newer with [the schema dependencies](checks/requirements.txt). Run the following commands in the package directory.

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
(cd lean && lake build)
python3 -B checks/verify_source.py
python3 -B checks/fibres.py checks/demo.json
python3 -B checks/score.py checks/pairs.json
python3 -B checks/verify.py
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The [Challenge](lean/palomar/StrandFibres/Challenge.lean) imports shared definitions. Its placeholders mark the targets of the [Comparator configuration](lean/palomar/StrandFibres/comparator.json). The [Solution](lean/palomar/StrandFibres/Solution.lean) invokes the library proofs. The [audit](lean/scripts/Audit.lean) follows declaration dependencies through the library and Solution. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The Comparator driver checks fresh exports in Lean, verified Con-Ron and NanoDa. The route check reads the audit output and compares it with the proof references and [statement map](docs/theorem-map.tsv).

The [exact tests](checks/verify.py) exercise root collisions, polynomial interpolation and descendant channels. They compare the pair [scores](checks/score.py) to independent pruning on branching trees and invert the outgroup equation to check the conditional pair laws. The [fibre certificate](checks/demo_certificate.json) and [pair scores](checks/pairs_certificate.json) are reproducible exact examples.

The PDF snapshot uses Poppler's `pdftotext`. To typeset the manuscript, run `tectonic docs/paper.tex` in a separate copy.

The [source archive](palomar-source.zip) includes the paper, Lean sources, metadata and checkers. The checksum and manifest are external. In the catalogue copy verify them with the following commands.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```
