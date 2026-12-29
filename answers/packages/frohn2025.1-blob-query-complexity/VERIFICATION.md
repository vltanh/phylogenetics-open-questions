# Verification

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and Mathlib. The checks use Python 3.10 or later with the packages in [requirements.txt](checks/requirements.txt). Run from the package root.

```sh
python3 -B checks/catalogue.py --schema
python3 -B lean/scripts/check_package.py
python3 -B checks/verify.py
python3 -B checks/stress.py
(cd lean && lake build && lake build blob-smoke counted-smoke)
lean/.lake/build/bin/counted-smoke
python3 -B checks/networks.py --lean
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

## Proofs and statements

The [export checker](lean/scripts/sync_challenge_defs.py) matches each challenge and solution theorem to a named library declaration. The [Challenge](lean/palomar/BlobQueries/Challenge.lean) imports definitions and contains the placeholders. The [Solution](lean/palomar/BlobQueries/Solution.lean) uses the proof library. The [declaration audit](lean/scripts/Audit.lean) applies `collectAxioms` throughout the library and Solution and records proof dependencies. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [Comparator driver](checks/comparator.py) runs the audit, exports Challenge and Solution and checks the [targets](lean/palomar/BlobQueries/comparator.json) using Lean, NanoDa and verified Con-Ron. It needs the corresponding executables from the pinned toolchain. Temporary exports go under the local Lake build directory.

The [route checker](checks/check_routes.py) compares the numbered proof references in the TeX source with the snapshot and the dependencies obtained from that audit, grouped by paper label. The [proof map](docs/FORMALIZATION.md) explains the scope of the statements.

## Algorithm checks

The [network checks](checks/networks.py) build binary directed networks. For each restriction they retain ancestors, delete arcs and test connectivity. They compare the resulting splits with an intersection over switchings, run both adjacency algorithms and check global B entries from distances. The double columns are tested with and without unused groups and unary subdivisions. Tests on tree families also exercise cases in which a local answer is more resolved than the global quartet.

With `--lean`, the same program sends quartet answers and expected split masks to [BlobSmoke](lean/scripts/BlobSmoke.lean). This executable checks both the pure and guarded reconstruction programs. The [centroid checks](checks/verify.py) compare against tree families. [Stress tests](checks/stress.py) use independently computed distances on long stems, caterpillars and balanced trees. [CountedSmoke](lean/scripts/CountedSmoke.lean) exercises the counted query primitives.

## Archive and paper

In the catalogue copy, verify the stored files before rebuilding the PDF.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [source archive](palomar-source.zip) contains the paper, the Lean project and the checks. The archive and its outer checksums are excluded from the archive itself. To typeset the paper use `tectonic docs/paper.tex` in a separate copy. The diagrams are drawn in TeX.
