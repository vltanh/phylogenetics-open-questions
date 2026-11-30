# Palomar package

The selected Lean project is `lean/`. Its interface and pinned environment follow `fischer2025-perfect.3-fixing-taxon-extremum`.

| Item | Path |
|---|---|
| Root metadata | `lean/formalization.yaml` |
| Independent Challenge | `lean/palomar/AstralRatio/Challenge.lean` |
| Solution | `lean/palomar/AstralRatio/Solution.lean` |
| Comparator configuration | `lean/palomar/AstralRatio/comparator.json` |
| Matching interface metadata | `lean/palomar/AstralRatio/formalization.yaml` |
| Main library | `lean/AstralRatio/Main.lean` |
| Pinned environment | `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` |
| Future axiom-inspection commands | `lean/scripts/Audit.lean` |
| Definition/signature synchronization | `lean/scripts/sync_challenge_defs.py` |

**Status:** source-reviewed submission draft. Lean elaboration, compilation, kernel checking, Comparator, and NanoDa have not been run; no submission has been made. Intentional target holes occur only in the independent Challenge. The Solution and proof library contain complete proof source.

The Challenge imports only Mathlib and includes the independent definitions needed to state its targets. The Solution imports the proof library and does not import the Challenge. All Lean files have module headers, and definition-bearing files use exposed public sections. Static synchronization checks compare the target signatures and duplicated definitions.

Immutable source coordinates are recorded in `PALOMAR.json`. The isolated source snapshot has this question package at its root and exactly one root license, without unrelated projects. The deterministic `palomar-submission.zip` contains that source payload and its per-file SHA-256 manifest. Archive outputs and source coordinates are external to the payload to avoid self-referential hashes.

Review `VERIFICATION.md` and run the static synchronization/package checks before an external verification workflow. The prepared archive and source snapshot are deliverables; the task does not include making a Palomar submission.
