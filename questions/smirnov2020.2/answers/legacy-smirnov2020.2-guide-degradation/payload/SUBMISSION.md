# Prepared Palomar submission

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`, a pinned Lean project in `lean/`, independent Challenge/Solution statements, comparator configuration and v0.4 metadata under `lean/palomar/GuideDegradation/`.

- **Project path:** `smirnov2020.2-guide-degradation/lean`
- **Challenge:** `GuideDegradation.Challenge`
- **Solution:** `GuideDegradation.Solution`
- **Targets:** 17, listed in `comparator.json` and `statement-map.json`
- **Metadata:** `lean/palomar/GuideDegradation/formalization.yaml`
- **Archive:** `submission.zip`; SHA-256 in `submission.zip.sha256`
- **Source snapshot:** per-file hashes in `MANIFEST.sha256`

The archive contains one top-level `smirnov2020.2-guide-degradation/` directory. Dependencies are pinned but not vendored; obtain them using Lake in an environment that permits network access.

The Challenge imports only Mathlib and copies `GuideDegradation/Defs.lean` exactly. The Solution imports the proof library and restates each target's exact declaration header. Run `python lean/scripts/sync_submission.py --check` to check this source correspondence. Only Challenge declarations have intentional proof holes.

Before an external submission, run `lake build`, `lake env lean scripts/Audit.lean`, and Comparator in a suitable environment. They were not run for this uncompiled proof draft. The audit rejects dependencies outside the three standard axioms. Comparator enables NanoDa and permits only those axioms. A package is prepared here; no external Palomar submission, acceptance, author endorsement or human review is claimed.

Rebuild the deterministic source archive with `python checks/package.py`. Validate it without mutation with `python checks/package.py --check`.
