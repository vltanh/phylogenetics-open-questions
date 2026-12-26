# Palomar handoff

The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and is prepared for submission validation. It has **not** been submitted, accepted, compiled, or kernel-verified.

## Entry points

- Project directory: `lean/`
- Toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (`v4.37.0-rc1`)
- Challenge module: `GhostMemory.Challenge`
- Solution module: `GhostMemory.Solution`
- Comparator configuration: `lean/palomar/GhostMemory/comparator.json`
- v0.4 metadata: `lean/palomar/GhostMemory/formalization.yaml`
- Main paper: `docs/paper.pdf`
- Archive: `submission.zip`; checksum: `submission.sha256`

The independent Challenge imports only Mathlib and restates the concrete definitions with 23 deliberate proof holes. Solution independently replays the entire proof source, imports only Mathlib, and contains no proof holes. The library and Solution were source-reviewed; no compiled dependency claim is made.

## Checks already executed

```bash
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/static_audit.py
python checks/package.py --check
```

The vendored metadata schema is the official `mathlib-initiative/formalization.yaml` v0.4 schema used for this audit. `checks/package.py` rebuilds an archive with fixed ZIP timestamps and an exact payload manifest.

## Remaining validation before representing it as verified

From `lean/`, obtain the pinned dependencies, compile the proof library and both Palomar modules, execute `scripts/Audit.lean`, and run the official Comparator using the supplied JSON configuration. The configuration enables NanoDa and permits only the standard dependency axioms `propext`, `Quot.sound`, and `Classical.choice`. Resolve elaboration/API issues without weakening statements or inserting admissions. Confirm the exact dependency report rather than assuming the allowed ceiling is the actual set.

The original user explicitly did not require compilation, so these steps were not run. The draft is mathematically and textually reviewed, not kernel-certified. No external review request or author contact was made.

## Disclosure for submission

Use the scope and automation sections of `formalization.yaml`: this is an AI-authored partial result for an explicit ghost-transparent model. It is not a solution of all biological FS+ handling in Hein or MACSE, and the original catalogue question remains open. `CHECKPOINT.md` records the substantive missing bridge. No peer-reviewed novelty or human-author endorsement should be inferred.
