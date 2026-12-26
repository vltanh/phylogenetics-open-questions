# Prepared Palomar submission

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Files to select

Project root: `lean/`.

- Challenge: `lean/palomar/PatternFPTAS/Challenge.lean`
- Solution: `lean/palomar/PatternFPTAS/Solution.lean`
- Metadata: `lean/palomar/PatternFPTAS/formalization.yaml`
- Comparator: `lean/palomar/PatternFPTAS/comparator.json`
- Paper: `docs/paper.pdf`
- Reproducible complete archive: `submission/chor2005.5-pattern-fptas-palomar.zip`
- File manifest: `submission/manifest.json`
- Archive checksum: `submission/SHA256SUMS`

The archive extracts into `chor2005.5-pattern-fptas/`, which includes its own Apache-2.0 license. Dependencies and the toolchain are pinned to Lean/Mathlib `v4.37.0-rc1`, matching the reference project. `autoImplicit = true` is explicit because the sources use implicit variables.

## Target design

The Challenge and Solution independently import Mathlib. They use identical definitions for the finite model, pruning tables and integer score.

`python3 lean/scripts/sync_palomar.py --check` verifies generation without invoking Lean. `python3 checks/audit_sources.py` checks the source-level admission and statement boundary. Both commands check source files.

The configuration permits only `propext`, `Quot.sound`, and `Classical.choice`, and enables NanoDa. The target axiom printer is `lean/scripts/Audit.lean`.

## Rebuild and inspect

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 checks/package.py
python3 checks/package.py --check
```

From `lean/`, run `lake build` with the pinned dependencies. Before a publication-level novelty claim, obtain and inspect the full text of the recent small-ML preprint credited in the manuscript and research log.
