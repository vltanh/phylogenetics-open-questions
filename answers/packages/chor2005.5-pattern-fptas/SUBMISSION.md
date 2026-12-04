# Prepared Palomar submission

The pinned build passed. Lean, NanoDa and verified con-ron accepted all 15 targets locally.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/paper.tex` and `docs/paper.pdf`, an independent Lean project in `lean/`, a modular proof library, and Palomar Challenge/Solution modules with metadata and Comparator configuration.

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

Both independent modules import only Mathlib. Identical copied definitions cover the actual tree, branch parameters, likelihood, grid, bins, trimming, finite dynamic program, integer score, and winner. Solution contains all proof-library definitions and proofs in namespace `PatternFPTASChallenge`. Challenge contains the same definitions and the 15 target statements with deliberate proof holes. Neither independent module imports the other or the proof library.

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
