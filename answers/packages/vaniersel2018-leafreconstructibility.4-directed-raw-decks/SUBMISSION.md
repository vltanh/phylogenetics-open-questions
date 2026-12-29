# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain), [Lake dependencies](lean/lake-manifest.json) and Python 3 with [the schema dependencies](checks/requirements.txt). Run from the package directory.

```sh
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
python3 -B checks/check_routes.py
python3 -B checks/verify.py
```

The [Challenge](lean/palomar/RawDeck/Challenge.lean) imports shared definitions and contains statement placeholders. The [Solution](lean/palomar/RawDeck/Solution.lean) invokes the library proofs. The [driver](checks/comparator.py) runs the [audit](lean/scripts/Audit.lean) and compares fresh exports in Lean, verified Con-Ron and NanoDa using the [target configuration](lean/palomar/RawDeck/comparator.json). The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The route check reads `lean/.lake/route_deps.tsv` from the audit. Package checks validate the [metadata](lean/palomar/RawDeck/formalization.yaml), exported statements and [proof map](docs/theorem-map.tsv).

The [decoder tests](checks/raw_decks.py) use literal graph deletion, iterative suppression, independent renaming and exact isomorphism search. The [counterexample tests](checks/parity.py) check graph structure, proper restrictions and separation of the full graphs. Run with assertions enabled. Use `tectonic docs/paper.tex` in a separate copy for typesetting.

The catalogue copy includes the [source archive](palomar-source.zip). Verify the outer checksums and archive contents there.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

For a clean replay unpack the archive under `vaniersel2018-leafreconstructibility.4-directed-raw-decks` and run the local commands there. The archive omits generated Lake files, the outer manifest and its own checksum.
