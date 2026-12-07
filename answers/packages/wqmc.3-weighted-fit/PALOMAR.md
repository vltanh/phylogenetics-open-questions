# Palomar package

The pinned Lean project is `lean/`. Its public submission interface follows the reference directory `fischer2025-perfect.3-fixing-taxon-extremum` and the v0.4 metadata layout.

| Item | Path |
|---|---|
| Root metadata | `lean/formalization.yaml` |
| Independent Challenge | `lean/palomar/WeightedFit/Challenge.lean` |
| Solution | `lean/palomar/WeightedFit/Solution.lean` |
| Comparator configuration | `lean/palomar/WeightedFit/comparator.json` |
| Matching interface metadata | `lean/palomar/WeightedFit/formalization.yaml` |
| Main library | `lean/WeightedFit/Main.lean` |
| Pinned environment | `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` |
| Library and Solution axiom audit | `lean/scripts/Audit.lean` |
| Definition/signature synchronization | `lean/scripts/sync_challenge_defs.py` |

The Challenge carries the independent definitions and target statements. The Solution imports the proof library. Comparator accepts the proofs with Lean, NanoDa and verified Con-Ron, and the project axiom audit covers the library and Solution.

The archive contains the standalone project and proof document. `PALOMAR.json` pins its source revision. The checksums verify the archive and its files.
