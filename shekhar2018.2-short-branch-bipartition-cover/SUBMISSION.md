# Palomar handoff

Mathematical result: **Claimed** for the original tighter-bounds question, including the joint exponential scale and candidate-space separation. Optimal exponential constants remain open.

Submission status: prepared source package; **not submitted**. The supplied Lean proofs are source-reviewed, uncompiled drafts.

- Project path: `shekhar2018.2-short-branch-bipartition-cover/lean`.
- Challenge: `palomar/BipartitionCover/Challenge.lean`.
- Solution: `palomar/BipartitionCover/Solution.lean`.
- Comparator: `palomar/BipartitionCover/comparator.json`.
- Metadata: `palomar/BipartitionCover/formalization.yaml`.
- Lean/Mathlib pin: `v4.37.0-rc1`, complete inherited Lake manifest.
- Targets: 54, exact matching signatures and shared definitions.

The immutable source commit and PR are recorded by the coordinating agent after upload. The isolated source snapshot excludes unrelated historical Lean sources and retains the identical reviewed source files, manuscript, checks, and root LICENSE. Generated handoff receipts and archives are added afterward to the review branch.

Before external submission, from the project path:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
# Run the official Palomar Comparator with the supplied JSON in its supported sandbox.
```

Compilation, kernel replay and Comparator/NanoDa are intentionally unexecuted in this turn. The Challenge's 54 `sorry` placeholders are intentional submission targets; the supplied proof library and Solution contain none. The only permitted axioms are Lean/Mathlib's `propext`, `Classical.choice` and `Quot.sound`.

Use the manuscript's correspondence table to review the finite-law model interfaces before submission. The biological MSC interpretation uses credited standard probability facts, and no stronger formal scope should be advertised.

## Archive and immutable source

`PALOMAR_SUBMISSION.json` in the review branch records the exact repository commit and repository-relative project, comparator, and metadata paths. Run `python3 checks/build_submission.py` to reproduce the deterministic `submission.zip`. `MANIFEST.sha256` lists the archived source hashes and root license; `submission.zip.sha256` records the archive hash. The ZIP and handoff receipt are generated after the isolated source snapshot.
