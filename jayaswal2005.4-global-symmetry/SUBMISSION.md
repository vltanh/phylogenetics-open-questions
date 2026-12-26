# Palomar handoff

Research status: **Partial** for the original statistical question. Mathematical proof drafts are complete at the stated finite scope, source-reviewed and **uncompiled**.

The deterministic `submission.zip` contains the paper, independent Challenge/Solution, canonical proof library, pinned dependencies, v0.4 metadata and offline schema, exact checks, source/claim map and manifest. This is a prepared submission package; it has not been uploaded to or accepted by Palomar.

## Entry points

- Project directory: `lean/`
- Challenge: `palomar/GlobalSymmetry/Challenge.lean`
- Solution: `palomar/GlobalSymmetry/Solution.lean`
- Comparator: `palomar/GlobalSymmetry/comparator.json`
- Metadata: `palomar/GlobalSymmetry/formalization.yaml`
- Pinned Lean/Mathlib: `v4.37.0-rc1`; Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- Independent theorem targets: 19

## Review and execution

```bash
python checks/verify.py
python checks/static_audit.py
python checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the official Comparator against the supplied JSON configuration with NanoDa enabled. Only standard `propext`, `Classical.choice`, `Quot.sound` are permitted. Challenge holes are intentional and excluded from the proof-development hole count.

Inspect `FORMALIZATION.md` before submission. The graph scheduler, normalization background, and statistical questions are precisely separated from the finite formal targets. Human review, kernel replay and comparator execution are pending; do not report them as completed.
