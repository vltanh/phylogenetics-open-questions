# Verification record

Date: 2026-11-29.

## Completed

- Read the original Durden-Sullivant model and question (arXiv:1705.06993; published DOI 10.1007/s11538-018-0399-1).
- Two independent derivations/reviews of the local star-overlap mechanism.
- Exact SymPy reconstruction of both 6-by-6 Jacobians from the published rational k=2 signal map.
- Four exact left/right inverse-matrix identities, two exact vector products, and both strictly positive resolving-edge-defect derivatives.
- Independent determinant values checked exactly.
- Lean API source review against the pinned Mathlib revision.
- Source scan excluding deliberate Challenge goals found no `sorry`, `admit`, or custom `axiom` declarations.
- Palomar v0.4 metadata validated against its published JSON schema.
- Manuscript compiled with pdfLaTeX; all four pages rendered and visually checked for readable equations, tables, references, and margins.

## Not performed

- Lean compilation, elaboration, or kernel checking.
- Execution of the supplied axiom-audit commands.
- Palomar statement comparator or secondary-kernel checking.
- External human review, publication-priority certification, or submission.

Therefore the correct label is **source-reviewed, uncompiled Lean proof draft**.
The mathematical argument is fully written; unresolved elaboration issues may
remain until compilation. Exact algebra checks establish the rational
certificate but do not alone establish the analytic local-inverse theorem.

## Pins

- Lean: `v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Run `python checks/verify.py` from the question directory for the exact checks.
The manuscript and target statements make only the k=2 claim; the continuation
note is excluded from proved claims and submission targets.
