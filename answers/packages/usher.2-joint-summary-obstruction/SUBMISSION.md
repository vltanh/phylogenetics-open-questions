# Palomar handoff

**Question:** `usher.2`; **research status:** Partial; **formal status:** source-reviewed and uncompiled.

Use `usher.2-joint-summary-obstruction/lean` as the Lean project path. The independent Challenge copies the definitions from `JointSummary/Defs.lean` and imports Mathlib alone. The Solution imports `JointSummary.Main` and restates each target exactly. Comparator configuration and v0.4 metadata are in `lean/palomar/JointSummary/`.

The library and Solution have zero admitted proofs and no added axioms; the Challenge has intentional holes. The first pending gate is Lean compilation, not a mathematical hypothesis silently supplied to a target. The package is prepared for review/submission and has not been sent to or accepted by Palomar.

```sh
python lean/scripts/source_audit.py
python checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/JointSummary/comparator.json
```

The last four commands are supplied for the recipient and were not run in this task. Building the Challenge intentionally emits warnings for its unproved target statements. The Solution proves the same targets through the source library. Keep the corrected balanced-four signed cost (two), the n=4 separate case and all scope qualifications during review.

## Archive and integrity

From this question directory, run `python checks/build_submission.py`. The deterministic `submission.zip` contains the paper source and PDF, research audit, complete Lean project, Palomar targets, and independent executable checks. `MANIFEST.json` records every payload size and SHA-256; `SHA256SUMS` records the archive digest. The build verifies every archived payload against its manifest.

The supplied archive is prepared for Palomar submission; it has not been submitted. The formalization metadata and independent Challenge/Solution structure follow the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout. Source review and finite computational checks do not substitute for Lean elaboration or kernel verification.
