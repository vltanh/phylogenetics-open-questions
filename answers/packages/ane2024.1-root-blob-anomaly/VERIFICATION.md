# Verification

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and Mathlib. The checks use Python 3.10 or later with the packages in [requirements.txt](checks/requirements.txt). Run from the package root.

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/verify.py
python3 -B checks/star.py
python3 -B checks/populations.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [export checker](lean/scripts/sync_challenge_defs.py) matches each challenge and solution theorem to a named library declaration, checking the generator output against the files on disk. The [Challenge](lean/palomar/RootBlob/Challenge.lean) contains the placeholders. The [Solution](lean/palomar/RootBlob/Solution.lean) uses the proved library. The [declaration audit](lean/scripts/Audit.lean) applies `collectAxioms` throughout the library and Solution and records proof dependencies. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [route checker](checks/check_routes.py) compares the numbered proof references in the TeX source with the snapshot and the dependencies obtained from that audit, grouped by paper label. The [proof map](docs/FORMALIZATION.md) explains the interpretation of the formal hypotheses.

The [Comparator driver](checks/comparator.py) uses the [target configuration](lean/palomar/RootBlob/comparator.json), exports Challenge and Solution, and checks them using Lean, NanoDa and verified Con-Ron. It requires the corresponding executables from the pinned toolchain. It writes temporary exports under the local Lake build directory.

## Independent calculations

The [tree checks](checks/verify.py) use path distances to compute quartets and exact elimination to test semidefiniteness. They enumerate repeated-index assignments to test the finite correction. The [star checks](checks/star.py) enumerate labelled allocations with rational weights.

The [network checks](checks/populations.py) propagate full labelled genealogies using pure-death transition probabilities. They compare quartet restrictions with first-merger calculations, including an extra sample, and integrate parental assignments by Dirichlet moments. Pairs of deterministic routes give an independent value of the contrast by exact summation. The checks cover both inheritance endpoints, intermediate correlation, zero lengths, switching support, slice bounds and padded-clock convolution. They use the Python standard library.

## Archive and paper

In the catalogue copy, verify the stored files before rebuilding the PDF.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [source archive](palomar-source.zip) contains the paper, the Lean project and the checks. The archive and its outer checksums are excluded from the archive itself. To typeset the paper use `tectonic docs/paper.tex` in a separate copy. The diagrams are drawn in TeX.
