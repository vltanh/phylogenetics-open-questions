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
| Future axiom-inspection commands | `lean/scripts/Audit.lean` |
| Definition/signature synchronization | `lean/scripts/sync_challenge_defs.py` |

The Challenge imports only Mathlib and includes independent definitions for all 15 target statements, including the entire seven-leaf metric tables. The Solution imports the proof library and does not import the Challenge. Its target headers are generated from the same source headers. All submitted Lean files use module headers; definition-bearing files use exposed public sections.

**Status:** submission source prepared, source-reviewed, and uncompiled. The Challenge's 15 intentional holes are separate from the complete Solution and proof library. No Palomar submission, Comparator run, NanoDa run, or kernel verification is claimed. Immutable source coordinates are recorded in the adjacent `PALOMAR.json`. The isolated source snapshot contains this package at the repository root and exactly one root license. `palomar-submission.zip` contains the same source payload and its per-file checksum manifest; its SHA-256 is recorded alongside it. Coordinates and archive outputs are external to the payload to avoid a self-referential hash.

Before executing a formal verification workflow, run the synchronization check and review `VERIFICATION.md`. Original metric-weight attribution is explicitly unresolved in the manuscript and source record; this does not alter the self-contained target definitions.
