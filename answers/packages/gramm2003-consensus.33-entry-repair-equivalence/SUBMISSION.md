# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3 with [the schema dependencies](checks/requirements.txt). Run the commands from this package directory.

```sh
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
python3 -B checks/check_routes.py
python3 -B checks/verify.py
python3 -B checks/repair.py < checks/example.json
```

The library uses the Lean standard library. The [Challenge](lean/palomar/EntryRepair/Challenge.lean) imports the definitions and has intentional placeholders for the [Comparator targets](lean/palomar/EntryRepair/comparator.json). The [Solution](lean/palomar/EntryRepair/Solution.lean) invokes the library proofs. The [Comparator driver](checks/comparator.py) runs the [declaration audit](lean/scripts/Audit.lean) and checks fresh exports with Lean, verified Con-Ron and NanoDa. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit writes `lean/.lake/route_deps.tsv` for the route check.

The [package checks](checks/check_package.py) validate [metadata](lean/palomar/EntryRepair/formalization.yaml), generated signatures, proof coverage and the [theorem map](docs/theorem-map.tsv). The [executable tests](checks/verify.py) compare direct feasibility with graph colorings, deletion searches and padded instances, and check transformations and weighted optima. Run with assertions enabled. To typeset the manuscript use `tectonic docs/paper.tex` in a separate copy.

The catalogue copy includes the [source archive](palomar-source.zip), its checksum and an outer manifest. Verify these in that copy.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

For a fresh replay, unpack the archive under `gramm2003-consensus.33-entry-repair-equivalence` and run the local commands there. The archive omits generated Lake files, the outer manifest and the archive checksum.
