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
| Local axiom-inspection commands | `lean/scripts/Audit.lean` |
| Definition/signature synchronization | `lean/scripts/sync_challenge_defs.py` |

The Challenge imports only Mathlib and includes independent definitions for all 15 target statements, including the entire seven-leaf metric tables. The Solution imports the proof library and does not import the Challenge. Its target headers are generated from the same source headers. All submitted Lean files use module headers; definition-bearing files use exposed public sections.

The pinned build and local axiom audit passed for all 15 targets. The
independent Challenge carries the intentional proof placeholders. Comparator and
NanoDa validation are pending. `PALOMAR.json` records the original source snapshot.
The refreshed `palomar-submission.zip` contains the integrated project and its
per-file checksum manifest. The archive checksum is recorded alongside it.

The synchronization, build, and audit commands are in `VERIFICATION.md` and the README. Original metric-weight attribution is explicitly unresolved in the manuscript and source record; this does not alter the self-contained target definitions.
