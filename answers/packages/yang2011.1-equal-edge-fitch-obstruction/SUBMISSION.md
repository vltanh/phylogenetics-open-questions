# Palomar submission package

**Partial result.** The finite characterization applies at height two with identical channels on every edge and uniform tie breaking.

## Package contents

- `docs/paper.pdf` and `docs/paper.tex`: complete manuscript.
- `lean/EqualEdgeFitch/` contains the canonical-history definitions and proofs.
- `lean/palomar/EqualEdgeFitch/Challenge.lean`: independent copied definitions and
  theorem targets with intentional proof placeholders.
- `lean/palomar/EqualEdgeFitch/Solution.lean`: independent full proof replay with
  the same definitions and target statements; no implementation imports.
- `comparator.json`: target and standard-axiom policy.
- `formalization.yaml` gives the v0.4 metadata, exact statement map and verification scope.
- `lean/scripts/Audit.lean` prints the axiom dependencies of the mapped declarations.
- `checks/`: mathematical, source synchronization, metadata, and package checks.
- `submission/yang2011.1-palomar.zip`, manifest, and SHA-256 receipt.

Run `python checks/build_package.py` from the question directory to rebuild the
archive deterministically. It excludes TeX intermediates, caches, and itself.

The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

[COVERAGE.md](COVERAGE.md) relates the canonical-history model to the manuscript’s counting argument.
