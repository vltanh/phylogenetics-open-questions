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
| Library target axiom inventory | `lean/scripts/Audit.lean` |
| Definition/signature synchronization | `lean/scripts/sync_challenge_defs.py` |

**Status:** the pinned build, target axiom audit and local Lean-kernel Comparator replay passed for all 13 targets. NanoDa replay and external Palomar submission are pending. The independent Challenge has 13 intentional theorem placeholders.

The Challenge imports only Mathlib and includes the independent definitions needed to state its targets. The Solution imports the proof library and does not import the Challenge. All Lean files have module headers, and definition-bearing files use exposed public sections. Static synchronization checks compare the target signatures and duplicated definitions.

The coordinates in `PALOMAR.json` identify the original standalone snapshot. The deterministic `palomar-submission.zip` contains the revised package at its root with an Apache-2.0 license and a per-file SHA-256 manifest. The coordinate record and generated archive are external to the payload.

Review `VERIFICATION.md` and run the static synchronization/package checks before an external verification workflow. The prepared archive and source snapshot are deliverables; the task does not include making a Palomar submission.
