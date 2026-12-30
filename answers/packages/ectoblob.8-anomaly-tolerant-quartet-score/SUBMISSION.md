# Verification

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib, ECToBlob and their dependencies. The checks use Python 3.10 or later with the packages in [requirements.txt](checks/requirements.txt). Run from the package root.

```sh
python3 -B checks/catalogue.py --schema
python3 -B lean/scripts/check_alignment.py
python3 -B checks/count_check.py
python3 -B checks/independent_graft.py
(cd lean && lake build)
python3 -B checks/check_anchors.py --lean
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

## Proofs and statements

The [export checker](lean/scripts/sync_challenge_defs.py) matches each challenge and solution theorem to a named library declaration. The [Challenge](lean/palomar/AnomalyScore/Challenge.lean) imports definitions and pinned external mathematics and contains the placeholders. The [Solution](lean/palomar/AnomalyScore/Solution.lean) uses the proof library. The [declaration audit](lean/scripts/Audit.lean) applies `collectAxioms` throughout the library and Solution and records proof dependencies. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [Comparator driver](checks/comparator.py) runs the audit, exports Challenge and Solution and checks the [targets](lean/palomar/AnomalyScore/comparator.json) using Lean, NanoDa and verified Con-Ron. It needs the corresponding executables from the pinned toolchain. Temporary exports go under the local Lake build directory.

The [route checker](checks/check_routes.py) compares the numbered proof references in the TeX source with the snapshot and the dependencies obtained from that audit, grouped by paper label. The [proof map](docs/FORMALIZATION.md) explains the scope of the statements.

## Algorithm checks

The [anchor tests](checks/check_anchors.py) compare the cubic sweep with exhaustive subset predicates, permute quartet orders, and exercise ties, anomalies and conflicting rows. On binary trees they recover the topology inferred independently from edge deletion. Synthetic rows include off-line data away from a bridge. With `--lean`, they send ordered counts and split masks to [StartSmoke](lean/scripts/StartSmoke.lean), which executes the Lean count program.

The [graft tests](checks/independent_graft.py) enumerate binary trees and verify distances, gains and maximizing splits by exact arithmetic. The [count tests](checks/count_check.py) use binomial expectations and a small anomalous example.

## Archive and paper

In the catalogue copy, verify the stored files before rebuilding the PDF.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [source archive](palomar-source.zip) contains the paper, the Lean project and the checks. The archive and its outer checksums are excluded from the archive itself. To typeset the paper use `tectonic docs/paper.tex` in a separate copy. The figure is drawn in TeX.
