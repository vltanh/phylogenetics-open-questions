# Verification record

## Mathematical and source review

- Read the original 2006 discussion and the expanded 2007 Section 4.4,
  Lemma 4.10. The historical question is already answered there.
- Derived the additive shift, harmonic product potential, maximal recurrence,
  finite error allowance, two-sided diagonal bound, and product-base optimum.
- Coordinating-agent review independently checked the recurrence and the
  finite bounds on 2,601 states, including 51 diagonal states.
- The paper's eleven target statements use the same rational domains, boundary
  assumptions, and inequalities as their Lean drafts.
- The algorithmic interpretation and original tree/Steiner correctness are
  explicitly external. Recurrence sharpness does not imply a BNPP lower bound.

## Independent exact computation

`python3 checks/verify.py` passed:

| Check | Count |
| --- | ---: |
| Recurrence against independent binomial convolution | 1,681 cells |
| Upper and absolute-error certificates | 1,681 cells |
| Diagonal rate and error certificates | 101 budgets |
| All small stopping/branching policy values | 177 values |
| Feasible product-potential base comparisons | 660 cases |
| State-guess budget trade-offs | 2,541 cases |

All arithmetic is exact integer or rational arithmetic. No floating-point
comparison is used. `checks/verification-results.json` is the machine-readable
record. These are supporting checks, not a proof for arbitrary budgets.

## Source and package checks

`checks/package.py` compares all eleven Main/Challenge/Solution signatures,
checks the independent definition-only import boundary, scans the proved
sources for admitted proofs and added axioms, and checks alignment metadata
against Comparator targets. It creates deterministic archives and verifies
their file bytes against the manifest. The latest static result is in
`checks/source-audit.json`.

The pure definitions are shared canonically. Challenge statements contain
intentional holes; Main and Solution contain complete proof scripts. The
dependency pins are copied from the requested reference project.

## Not executed

Lean compilation, elaboration, runtime axiom auditing, Comparator, and NanoDa
have **not** been run. No kernel-verified status is claimed. A source review
cannot exclude all elaboration errors. Commands for these later checks are
provided in `SUBMISSION.md`.

## Manuscript rendering

The final five-page PDF was built successfully from the committed LaTeX source.
All five pages were rendered and visually inspected; no clipping, overlaps,
unresolved references, or overfull boxes remain. Official v0.4 metadata-schema
validation and the final archive byte checks pass.

No Palomar submission, acceptance, independent human review, or original-author
endorsement is claimed.
