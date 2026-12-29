# Verification

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and their dependencies. The checks use Python 3.10 or later with the packages in [requirements.txt](checks/requirements.txt). Run from the package root.

```sh
python3 -B checks/catalogue.py --schema
python3 -B lean/scripts/check_package.py
python3 -B lean/scripts/audit_sources.py
(cd lean && lake build)
python3 -B checks/verify.py
python3 -B checks/mixed_tests.py --lean
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

## Proofs and statements

The [export checker](lean/scripts/sync_challenge_defs.py) matches each challenge and solution theorem to a named library declaration. The [Challenge](lean/palomar/AnchoredCycle/Challenge.lean) imports definitions and pinned external mathematics and contains the placeholders. The [Solution](lean/palomar/AnchoredCycle/Solution.lean) uses the proof library. The [declaration audit](lean/scripts/Audit.lean) applies `collectAxioms` throughout the library and Solution and records proof dependencies. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [Comparator driver](checks/comparator.py) runs the audit, exports Challenge and Solution and checks the [targets](lean/palomar/AnchoredCycle/comparator.json) using Lean, NanoDa and verified Con-Ron. It needs the corresponding executables from the pinned toolchain. Temporary exports go under the local Lake build directory.

The [route checker](checks/check_routes.py) compares the numbered proof references in the TeX source with the snapshot and the dependencies obtained from that audit, grouped by paper label. The [proof map](docs/FORMALIZATION.md) explains the scope of the statements.

## Algorithm checks

The [anchored tests](checks/verify.py) compare recursive displays with literal simple paths and suppression in binary cacti. They evaluate every order of the Fano data, test CL3 directly, and compare subset optimization with enumeration and a prefix bound. They check the saved [results](checks/results.json), [Fano input](checks/fano.json) and [certificate](checks/fano-solution.json). Zero-weight cases test the distinction between total weight and compatibility. The source audit checks the [generated inventory](checks/source_audit.json).

The [mixed tests](checks/mixed_tests.py) generate all binary cactus shapes and labelings with a designated root leaf for taxon sets of sizes four through six. They read cut rows and circular orders from restricted graphs. On five taxa the legal tables of the [inference program](checks/inference.py) are compared with the whole collection of graph tables. Partial inputs are checked against the intersection of matching graph tables. Weighted instances are checked by enumeration.

With `--lean`, the tests pass exact fixtures to [TestSmoke](lean/scripts/TestSmoke.lean). It evaluates the literal rule and triangle tests, joint search, forced closure and order optimization. It checks the returned maximizing orders directly. The tests exercise the implementation choices in Python. The Lean statements for the general solver concern arbitrary finite window plans satisfying the coverage condition.

## Archive and paper

In the catalogue copy, verify the stored files before rebuilding the PDF.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

The [source archive](palomar-source.zip) contains the paper, the Lean project and the checks. The archive and its outer checksums are excluded from the archive itself. To typeset the paper use `tectonic docs/paper.tex` in a separate copy.
