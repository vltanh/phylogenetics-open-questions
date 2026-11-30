# Palomar submission package

Status: **Partial** original question; **Claimed** finite four-leaf characterization.
The package is prepared for review/submission, and has not been submitted.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `docs/paper.pdf` and `docs/paper.tex`: complete manuscript.
- `lean/EqualEdgeFitch/`: explicit definitions and source-reviewed proof drafts.
- `lean/palomar/EqualEdgeFitch/Challenge.lean`: independent copied definitions and
  theorem targets with intentional proof placeholders.
- `lean/palomar/EqualEdgeFitch/Solution.lean`: independent full proof replay with
  the same definitions and target statements; no implementation imports.
- `comparator.json`: target and standard-axiom policy.
- `formalization.yaml`: official v0.4 schema metadata, exact statement map and
  uncompiled status.
- `lean/scripts/Audit.lean`: future executable `#print axioms` entry point.
- `checks/`: mathematical, source synchronization, metadata, and package checks.
- `submission/yang2011.1-palomar.zip`, manifest, and SHA-256 receipt.

Run `python checks/build_package.py` from the question directory to rebuild the
archive deterministically. It excludes TeX intermediates, caches, and itself.

Before any claim of kernel verification, run the pinned Lean build, axiom audit,
Comparator and NanoDa. These steps were not run in this work. The manuscript and
coverage record make the handwritten probability-representation bridge explicit.
The archive is not a claim of Palomar acceptance or of human review.
