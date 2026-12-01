# Palomar submission preparation

Prepared project path: `fischer2009.1-pendant-influence/lean`.

- Challenge: `palomar/PendantInfluence/Challenge.lean`
- Solution: `palomar/PendantInfluence/Solution.lean`
- Comparator policy: `palomar/PendantInfluence/comparator.json`
- Registry metadata: `palomar/PendantInfluence/formalization.yaml` (v0.4)
- Paper: `../docs/paper.pdf`
- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The Challenge and Solution are standalone, identically named statement/definition surfaces in separate modules. Solution includes the full explicit source proofs and imports Mathlib, not the Challenge or project library. The 18 intentional Challenge holes are specifications. The proved library and Solution contain no proof holes or added axioms.

## Completed

Mathematical/source review, exact independent tests, exact copied-source/signature synchronization, PDF build/render/visual review, and metadata-schema validation. These do not constitute Lean elaboration or kernel verification.

## Machine verification still required before a verified submission

From the project directory, in an environment supporting the pinned toolchain and Comparator:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_submission.py --check
lake env lake comparator --config=palomar/PendantInfluence/comparator.json
```

The Comparator configuration retains sandboxed Lean and NanoDa verification and allows only the standard `propext`, `Quot.sound`, and `Classical.choice` axioms. Do not relabel this package kernel verified until those checks actually pass. This session did not run them and did not submit anything to Palomar.

After source review and successful machine checks, pin the submitted project to its exact Git commit. The source manifest in `verification.json` records this draft's validation status without fabricating a commit or external acceptance.
