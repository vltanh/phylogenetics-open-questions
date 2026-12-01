# Palomar submission handoff

**Question:** `britton2007.3`. **Catalogue status: Partial.** The precise manuscript results are Claimed, with mathematical and source review complete.

## Entry points

- Paper: `docs/paper.pdf`; editable source: `docs/paper.tex`.
- Project path from repository root: `britton2007.3-gaussian-support-obstruction/lean`.
- Challenge: `lean/palomar/GaussianSupport/Challenge.lean`.
- Solution: `lean/palomar/GaussianSupport/Solution.lean`.
- Comparator configuration: `lean/palomar/GaussianSupport/comparator.json` (36 targets).
- Registry metadata: `lean/palomar/GaussianSupport/formalization.yaml`, validated against the official v0.4 schema.
- Archive: `submission.zip`, containing one top-level `britton2007.3-gaussian-support-obstruction/` directory, with paper, source, pinned Lean project, checks, provenance and license.
- Integrity: `MANIFEST.sha256` covers the payload; `submission.sha256` covers the archive.

## Verification status

Executed: exact rational computations, static definition/signature and source-token checks, independent mathematical and manuscript correspondence review, metadata validation, PDF compilation and visual inspection of all pages.

**Not executed:** Lean compilation/elaboration, kernel axiom audit, NanoDa/Comparator, or external submission. This is a reviewed formalization draft ready to hand off for those checks, not a kernel-certified result. Only the independent Challenge intentionally contains proof holes.

The implementation and Solution use the same mathematical definitions and statement signatures as the manuscript targets. Definitions in the Challenge are independent verbatim copies; it imports only Mathlib. Dependency pins follow `fischer2025-perfect.3-fixing-taxon-extremum`.

## Recipient commands

From this question directory, execute the arithmetic and static commands in `README.md`. For the deferred formal checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GaussianSupport/comparator.json
```

Comparator/NanoDa require the recipient's supported sandbox and tooling. No passing outcome is assumed. Follow `docs/independent-review.md` and the paper's correspondence table when reviewing statements.

To rebuild the PDF, run `latexmk -pdf paper.tex` from `docs/`. To refresh the archive after any edit, run `python3 checks/package_submission.py` from this directory. The package excludes build outputs and downloaded dependencies.
