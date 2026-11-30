# Palomar package

Project path: `fernandezbaca2019.3-good-forest-characterization/lean`.

The independent Challenge and Solution use namespace `GoodForestChallenge`.
There are **12 targets**, listed in the Comparator configuration and v0.4
metadata. `checks/theorem-map.json` maps every target to one of the manuscript's
six numbered results.

This package is prepared for submission. No external submission or acceptance
has occurred. The proofs were reviewed as source drafts; they have not been
compiled or kernel-verified.

## Reproduce and package

```sh
python3 checks/verify.py
python3 checks/static_audit.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ..
python3 checks/package.py
sha256sum -c submission.sha256
```

The package script validates the metadata against the included official v0.4
schema, compares Library/Challenge/Solution signatures, checks the pure
definition import boundary and scans proved sources for admitted proofs.
It creates a deterministic archive with fixed ZIP timestamps, a per-file
SHA-256 manifest, an archive checksum and `checks/source-audit.json`.
Static audits do not establish Lean elaboration or proof correctness.

## Later kernel and Comparator verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GoodForest/comparator.json
```

Only `propext`, `Quot.sound`, and `Classical.choice` are permitted by the
Comparator configuration. The Challenge's intentional statement holes are
separate from the supplied proof library and Solution.

## Scope and attribution

**Partial** for `fernandezbaca2019.3`. The numbered graph results include actual
component contraction, the exact binary connector count, weighted pruning and
the star-profile Set Cover equivalence. The full BuildNT program, its dynamic
maintenance bound, machine-based complexity classes and greedy MST program
refinement are outside formal scope. The general leaf characterization and
common-anchor reduction are established results of Rahman–Kaykobad and
Li–Toulouse, explicitly credited in the manuscript and source audit.
