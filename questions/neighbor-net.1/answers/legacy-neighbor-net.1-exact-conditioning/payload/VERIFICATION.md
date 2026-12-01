# Verification record

**Mathematical and Lean source review completed; Lean remains uncompiled.**

## Independent executable checks

`python checks/verify.py` passed. The saved deterministic output is
[`checks/results.json`](checks/results.json).

| Check | Count |
|---|---:|
| Exact entries checked in the two inverse products | 104,176 |
| Rational fast-product / inverse-round-trip vector comparisons | 225 |
| Singular values compared with numerical SVD | 680 |
| Exact small-instance NNLS optima | 36 |
| Candidate weight vectors with verified certificates | 144 |
| Certified zero coordinates checked against exact optima | 32 |

The literal interval matrix and literal signed difference matrix are constructed independently
of the fast product routines. Integer arithmetic checks both inverse identities for `2 ≤ n ≤ 16`.
Rational vectors check `A`, `Aᵀ`, `B`, `Bᵀ` and the inverse round trip. Numerical SVD compares the
entire singular multiset and the even/odd condition formulas for the same orders. These finite
checks support the implementation; they do not prove the all-order spectral theorem.

The NNLS reference enumerates all active sets using exact rational elimination for 12 fixtures
at each of `n = 2, 3, 4`. It tests projected inverse weights, zero weights, exact optimum weights,
and perturbed optimum weights. Dual feasibility, objective-gap, fitted-error, coefficient-error,
zero-gap-at-optimum and safe-screening assertions all passed.

## Source and statement review

Separate agents reviewed the compound/Fourier proof and the real NNLS certificate proof. They
compared used declarations with the pinned Mathlib source, corrected rewrite/API and cast issues,
and checked boundary optima and cyclic wrap cases. A final paper review checked the `n ≥ 2`
hypothesis, parity formulas, all certificate hypotheses and Proposition 5's squared/unsquared
stability correspondence. Details are in [`docs/source-review.md`](docs/source-review.md) and
[`docs/paper-lean-map.md`](docs/paper-lean-map.md).

The independent Challenge imports only Mathlib. Its definitions and theorem signatures are
copied from the literal library sources, with the corresponding Solution bodies using the
library proofs. `lean/scripts/sync_palomar.py --check` checks exact source correspondence.
`checks/validate_package.py` checks the metadata against the official v0.4 schema and scans
proof sources for admissions or added axioms. Expected Challenge holes are separate.

No Lean compilation, kernel check, executable Lean axiom audit, Comparator or NanoDa run was
performed. Source inspection cannot exclude elaboration failures. The supplied audit and replay
commands are instructions for subsequent formal review, not a claim that they ran successfully.

## Manuscript and archive

The five-page PDF was built with two pdfTeX passes, rendered, and visually reviewed on every
page. The final log has no overfull/underfull box or unresolved-reference warning. Formulas,
labels and references are legible without clipping or overlap.

`checks/package.py` creates a fixed-order, fixed-timestamp ZIP and a SHA-256 source manifest;
`checks/package.py --check` checks every member, size, hash, archive CRC and final checksum.
The bundle contains one question directory and all source needed for independent replay.
It has been prepared for Palomar review, without an external submission.

## Research scope

The 2004 efficiency request is labelled **Partial**; the exact spectral theorem is **Claimed**.
Classical inverse formulas, quadratic matrix products and prior improved NNLS implementations
are credited. The prior stopped repository screening is disclosed in the manuscript and audit.
No claim of a newly faster general optimizer, publication priority, human verification or
original-author endorsement is made.
