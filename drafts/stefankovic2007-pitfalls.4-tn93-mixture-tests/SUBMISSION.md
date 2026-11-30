# Palomar submission handoff

**Question:** `stefankovic2007-pitfalls.4`. **Status: Claimed**, a literature-derived resolution in the original fixed-composition positive model.

## Entry points

- Manuscript: `docs/paper.pdf`, with source `docs/paper.tex`.
- Project path from repository root: `stefankovic2007-pitfalls.4-tn93-mixture-tests/lean`.
- Independent Challenge: `lean/palomar/TN93Mixture/Challenge.lean`.
- Matching Solution: `lean/palomar/TN93Mixture/Solution.lean`.
- Comparator configuration: `lean/palomar/TN93Mixture/comparator.json`.
- Registry metadata: `lean/palomar/TN93Mixture/formalization.yaml`.
- Complete archive: `submission.zip`, with exactly one question directory at its root.
- Payload hashes: `MANIFEST.sha256`. Archive hash: `submission.sha256`.

## Verification boundary

Executed checks are recorded in `docs/verification.md` and `docs/independent-review.md`: direct rational Markov-law computations, statement/definition correspondence, static Lean source review, metadata schema checks, PDF build and page inspection, and archive byte/hash validation.

**Not executed:** Lean elaboration/compilation, kernel axiom audit, Palomar Comparator/NanoDa, or external submission. The supplied proof is a source-reviewed draft. Only the separate Challenge intentionally contains proof holes. Successful execution of the recipient commands below is not assumed.

## Recipient commands

From this directory:

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 checks/package_submission.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TN93Mixture/comparator.json
```

Comparator requires the recipient's supported Palomar tooling. Rebuild the paper with `latexmk -pdf paper.tex` from `docs/`, then refresh the archive after any edits.

The published 2024 topology invariants are credited prominently. The package claims an explicit positive-domain mixture deduction and formalization, not new invariants. The shared-composition assumption is documented from the original 2007 model definition. The standard general-tree quartet theorem and probabilistic strong law are credited external background; the mathematical targets formalized here are specified individually in the verification inventory.
