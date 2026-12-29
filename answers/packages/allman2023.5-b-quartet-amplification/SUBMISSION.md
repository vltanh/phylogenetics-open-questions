# Verification

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and their dependencies. The checks use Python 3.10 or later with the packages in [requirements.txt](checks/requirements.txt). Run from the package root.

```sh
python3 -B checks/catalogue.py --schema
python3 -B lean/scripts/check_package.py
python3 -B lean/scripts/audit_sources.py
(cd lean && lake build)
python3 -B checks/verify.py
python3 -B checks/scan_tests.py --lean
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

## Proofs and statements

The [export checker](lean/scripts/sync_challenge_defs.py) matches each challenge and solution theorem to a named library declaration. The [Challenge](lean/palomar/BlobAmplification/Challenge.lean) imports definitions and pinned external mathematics and contains the placeholders. The [Solution](lean/palomar/BlobAmplification/Solution.lean) uses the proof library. The [declaration audit](lean/scripts/Audit.lean) applies `collectAxioms` throughout the library and Solution and records proof dependencies. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [Comparator driver](checks/comparator.py) runs the audit, exports Challenge and Solution and checks the [targets](lean/palomar/BlobAmplification/comparator.json) using Lean, NanoDa and verified Con-Ron. It needs the corresponding executables from the pinned toolchain. Temporary exports go under the local Lake build directory.

The [route checker](checks/check_routes.py) compares the numbered proof references in the TeX source with the snapshot and the dependencies obtained from that audit, grouped by paper label. The [proof map](docs/FORMALIZATION.md) explains the scope of the statements.

## Algorithm checks

The [scalar tests](checks/verify.py) compare the support-restricted worklist with direct simultaneous inference on all five-taxon classifications and every seed subset of a six-taxon caterpillar. They include random tables, fan constructions and two-group errors. The output is checked against [results.json](checks/results.json). The source inventory is compared with [source_audit.json](checks/source_audit.json).

The [scan tests](checks/scan_tests.py) compare packed masks with scalar inference, check the trigger and depth of common-neighbor passes, and exercise optimal seed construction across different budgets. They test independent error probabilities using rational weights and trace loss of supporting rows at a bridge. The `--lean` flag sends instances to [TestSmoke](lean/scripts/TestSmoke.lean), which checks the trace, observations, scheduler, product pass and selected seeds using the executable Lean definitions.

## Archive and paper

In the catalogue copy, verify the stored files before rebuilding the PDF.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [source archive](palomar-source.zip) contains the paper, the Lean project and the checks. The archive and its outer checksums are excluded from the archive itself. To typeset the paper use `tectonic docs/paper.tex` in a separate copy.
