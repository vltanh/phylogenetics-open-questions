# Palomar submission handoff

**Question:** `susko2004.4`. **Catalogue status: Partial.** The precise manuscript results are Claimed, with mathematical and source review complete.

## Entry points

- Paper: `docs/paper.pdf`; editable source: `docs/paper.tex`.
- Project path from repository root: `susko2004.4-rate-curvature/lean`.
- Challenge: `lean/palomar/RateCurvature/Challenge.lean`.
- Solution: `lean/palomar/RateCurvature/Solution.lean`.
- Comparator configuration: `lean/palomar/RateCurvature/comparator.json` (38 targets).
- Registry metadata: `lean/palomar/RateCurvature/formalization.yaml`, validated against the official v0.4 schema.
- Archive: `submission.zip`, containing one top-level `susko2004.4-rate-curvature/` directory, with paper, source, pinned Lean project, checks, provenance and license.
- Integrity: `MANIFEST.sha256` covers the payload; `submission.sha256` covers the archive.

## Verification status

Executed: exact rational computations, static definition/signature and source-token checks, seven complete arbitrary-finite root/sign certificate checks using rational signed-remainder sequences, and independent mathematical/source review of both the original results and the polynomial extension. PDF inspection and final metadata/archive validation are recorded in the review documents when completed for this revision.

**Not executed:** Lean compilation/elaboration, kernel axiom audit, NanoDa/Comparator, or external submission. This is a reviewed formalization draft ready to hand off for those checks, not a kernel-certified result. Only the independent Challenge intentionally contains proof holes.

The implementation and Solution use the same mathematical definitions and statement signatures as the manuscript targets. Definitions in the Challenge are independent verbatim copies; it imports only Mathlib. Dependency pins follow `fischer2025-perfect.3-fixing-taxon-extremum`.

The Lean scope includes the actual finite-moment/polynomial bridge, second derivative, all three signs, exact root/time inverse, finite zero set, and degree/count bounds. The classical Sturm theorem, SymPy root solver, rational preprocessing, and certificate checker are external components, not formalized here. The three-rate four-change example is an exact computational illustration. `docs/NEXT_WORK.md` records an unproved proposal outside the claims and Palomar targets.

## Recipient commands

From this question directory, execute the arithmetic and static commands in `README.md`. For the deferred formal checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RateCurvature/comparator.json
```

Comparator/NanoDa require the recipient's supported sandbox and tooling. No passing outcome is assumed. Follow `docs/independent-review.md` and the paper's correspondence table when reviewing statements.

To rebuild the PDF, run `latexmk -pdf paper.tex` from `docs/`. To refresh the archive after any edit, run `python3 checks/package_submission.py` from this directory. The package excludes build outputs and downloaded dependencies.
