# Palomar submission notes

**Status: Partial** for catalogue question `chockalingam2020.1`; the scoped exact interval theorem is **Claimed**. This is a prepared, source-reviewed proof draft, not a reported successful machine verification or external submission.

- Project directory: `chockalingam2020.1-indel-acs/lean`.
- Toolchain and Mathlib: `v4.37.0-rc1`, with the committed lockfile.
- Challenge module: `palomar/IndelACS/Challenge.lean`.
- Solution module: `palomar/IndelACS/Solution.lean`.
- Comparator configuration: `palomar/IndelACS/comparator.json`, registering 20 targets.
- Metadata: `palomar/IndelACS/formalization.yaml`, schema v0.4.
- Paper: `../docs/paper.pdf`, with LaTeX source beside it.
- Reproduction: `../checks/verify.py`, `../checks/benchmark.py` and `scripts/sync_challenge.py --check`.

The Challenge imports only Mathlib, copies all substantive definitions and has one deliberate hole per registered theorem. The Solution imports the actual proof library and never imports the Challenge. Their theorem statements have identical source headers, checked by the generator. Source proofs are complete without admissions in the library and Solution.

Before reporting mechanical verification, run `lake build`, the supplied axiom audit and Comparator with the commands in the README, resolve elaboration issues, and inspect the allowed axioms. Comparator's NanoDa option is configured but has not been run. The package makes no claim about formal refinement of the Python frontier engine or suffix-array index.

`python3 checks/package_submission.py` builds a deterministic compressed archive, verifies every archived file byte for byte against its source and writes its SHA-256. The archive excludes build caches, temporary files and itself. No upload or submission is performed.
