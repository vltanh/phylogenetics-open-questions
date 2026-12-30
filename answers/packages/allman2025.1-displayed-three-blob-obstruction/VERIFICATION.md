# Verification

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and their dependencies. The checks use Python 3.10 or later with the packages in [requirements.txt](checks/requirements.txt). Run from the package root.

```sh
python3 -B checks/check_package.py --schema
(cd lean && lake build)
python3 -B checks/networks.py --lean
python3 -B checks/metric.py checks/triangle.json
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

## Proofs and statements

The [export checker](lean/scripts/sync_challenge_defs.py) matches each challenge and solution theorem to a named library declaration. The [Challenge](lean/palomar/ThreeBlob/Challenge.lean) imports definitions and pinned external mathematics and contains the placeholders. The [Solution](lean/palomar/ThreeBlob/Solution.lean) uses the proof library. The [declaration audit](lean/scripts/Audit.lean) applies `collectAxioms` throughout the library and Solution and records proof dependencies. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [Comparator driver](checks/comparator.py) runs the audit, exports Challenge and Solution and checks the [targets](lean/palomar/ThreeBlob/comparator.json) using Lean, NanoDa and verified Con-Ron. It needs the corresponding executables from the pinned toolchain. Temporary exports go under the local Lake build directory.

The [route checker](checks/check_routes.py) compares the numbered proof references in the TeX source with the snapshot and the dependencies obtained from that audit, grouped by paper label. The [proof map](docs/FORMALIZATION.md) explains the scope of the statements.

## Algorithm checks

The [literal checks](checks/verify.py) trace the switching graphs and compare quartet restrictions with the contraction. They evaluate the covariance and decoration formulas using rational arithmetic. The package driver verifies these results against [verification.json](checks/verification.json) and checks the statement inventory against [package_check.json](checks/package_check.json).

The [network checks](checks/networks.py) generate directed acyclic multigraphs, including parallel arcs. They classify centers independently by deleting a vertex and checking connectivity among the tips. Enumerating parental choices tests arm incidence, generic separation at explicit lengths, changes in covariance when a tree length varies and finite-sample bounds. With `--lean`, the checks send the exact distance supports and expected answers to [TestSmoke](lean/scripts/TestSmoke.lean), which executes the Lean rational program.

## Archive and paper

In the catalogue copy, verify the stored files before rebuilding the PDF.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [source archive](palomar-source.zip) contains the paper, the Lean project and the checks. The archive and its outer checksums are excluded from the archive itself. To typeset the paper use `tectonic docs/paper.tex` in a separate copy. The figure is drawn in TeX.
