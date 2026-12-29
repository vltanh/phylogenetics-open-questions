# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain), the [Lake manifest](lean/lake-manifest.json) and Python 3 with [the schema dependencies](checks/requirements.txt). Run the following commands in the package directory.

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
(cd lean && lake build)
python3 -B checks/ancestral_audit.py
python3 -B checks/radius_audit.py
python3 -B checks/radius_solver.py --self-test
python3 -B checks/radius_solver.py checks/example-radius.json --witnesses
python3 -B checks/cuts.py checks/cubic.json
python3 -B checks/resolve.py checks/profile.json --fixed 1 --witnesses
python3 -B checks/resolve.py checks/profile.json --q 2
python3 -B checks/verify.py --lean
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The [Challenge](lean/palomar/OPR/Challenge.lean) imports shared definitions. Its placeholders mark the targets of the [Comparator configuration](lean/palomar/OPR/comparator.json). The [Solution](lean/palomar/OPR/Solution.lean) invokes the library proofs. The [audit](lean/scripts/Audit.lean) follows declaration dependencies through the library and Solution. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The Comparator driver checks fresh exports in Lean, verified Con-Ron and NanoDa. The route check reads the audit output and compares it with the proof references and [statement map](docs/theorem-map.tsv).

The [ancestral enumeration](checks/ancestral_audit.py) counts changes on literal adjacency lists. The [radius audit](checks/radius_audit.py) tests arbitrary leaf states and the influence and unary promises. The [graph and algorithm tests](checks/verify.py) check Euler signing, threshold transfer, both axes of the alignment and conditional optimization against a separate state-cost dynamic program. [Executable Lean examples](lean/scripts/RunProfile.lean) take a JSON batch from the checker and return selected modes, costs, matrices and discrepancies.

The PDF snapshot uses Poppler's `pdftotext`. To typeset the manuscript, run `tectonic docs/paper.tex` in a separate copy.

The [source archive](palomar-source.zip) includes the paper, Lean sources, metadata and checkers. The checksum, manifest and separate variant packages are external. In the catalogue copy verify them with the following commands.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```
