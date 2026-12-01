# Verification record

Date: 2026-11-29 (America/Chicago).

## Completed

- Independent exact rational checks (`python checks/verify.py`):
  - 120 positive central-root source mixtures passed every certificate inequality.
  - 338 competing clock parameter checks spanned all nine edge roots and four internal-vertex roots on each topology.
  - 507 competing clock mixtures (all 169 pairs of root positions, at three mixture weights) were excluded by the certificate.
  - 108 left/right even-moment factorization identities were checked.
  - 128 even moments were checked against an independently enumerated probability law: all 512 edge-flip assignments, both root spins, four distinct topology fixtures.
  - All 2,048 corners of an eleven-coordinate error box strictly inside the theorem's tolerance passed the certificate.
  - An exact rate-mixture fixture confirmed the stated boundary: additional rate variation inside a class generally invalidates the even-even product identity.
- The 12 target statements have byte-identical headers in the library, Challenge and Solution.
- The theorem-free definitions copied into the Challenge match `Defs.lean` byte for byte.
- No admitted proofs or added axiom/constant declarations occur in proof libraries or Solutions. The Challenge's 12 holes are intentional.
- The v0.4 metadata validates against the official schema included here; the comparator names exactly these 12 targets.
- The Mathlib manifest is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Lean to `v4.37.0-rc1`.
- The parent agent reviewed the main algebra, the nine ultrametric support cases, scope and manuscript fidelity. It identified and corrected the error-bound target from nine matrix entries to the four actually used, and narrowed the numbered factorization lemma to the four concrete formalized topologies.
- A separate tensor-substitution agent independently reviewed `Model.lean` and `Central.lean`: concrete quartet products, ultrametric reversals, cancellation arguments, matching-case contradictions, central-edge positivity and all source-certificate arguments. It reported no concrete issue. This was source review, not execution.
- The five-page PDF was built with pdfLaTeX, rendered and visually reviewed. An extraneous automatic equation number was removed during review.

Machine-readable outputs are in `exact-results.json` and `source-results.json`.
The local schema copy is from the official `mathlib-initiative/formalization.yaml` v0.4 schema.

## Final package checks

- The coordinating agent re-ran the exact arithmetic and all 12 target/definition checks successfully.
- The added eleven-moment JSON example passes the executable certificate and returns a positive strict error radius.
- The metadata was independently checked against the official v0.4 schema.
- A final all-state GitHub PR search found no overlapping prior PR for this question ID.
- `python3 checks/package.py --check` verifies the deterministic archive and all payload checksums.

## Not performed

Lean elaboration or compilation; Lean kernel verification; transitive axiom audits;
Palomar Comparator or NanoDa execution; external submission; human peer review.

The delivered Lean files are **source-reviewed, uncompiled proof drafts**. Source synchronization
and finite exact tests do not establish compilation or kernel acceptance. The supplied
`lean/scripts/Audit.lean` is an audit command file, not an executed audit report.

## Formal boundaries

The finite Lean model is the concrete CFN Fourier monomial map. All observable subsets are
even. The necessary clock condition is ultrametric pair similarity. Standard CFN edge-flip
probability interpretation, clock interpretation through negative logarithms, and the
published split-union/six-leaf reduction are explicitly credited background. No separate
CTMC probability-space construction or whole-program refinement is claimed.

Question `matsen2008.4` remains partial: arbitrary source roots, additional within-class
rate mixtures, and general reversible substitution models are outside the proved certificate.
