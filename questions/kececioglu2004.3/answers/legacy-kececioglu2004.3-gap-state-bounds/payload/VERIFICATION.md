# Verification record

**Date:** 2026-11-29 (America/Chicago). **Research status:** Partial.

## Mathematical and source review

The manuscript and Lean sources were reviewed for their common mathematical
objects, assumptions and conclusions. The main statements are mapped in
`STATEMENTS.md`. The independent review is recorded in `INDEPENDENT_REVIEW.md`.
The literal column-mask recurrence, lossless row-block decoder, fixed zero-row
sentinel, sharp staircase witnesses, conditional joint probabilities, suffix
events, and explicit polynomial certificates were checked at source level.

The source inventory has **85 public theorem targets**. The Challenge has
intentional proof placeholders. The canonical modules and independent Solution
contain complete proof drafts without `sorry`, `admit`, custom axioms, or
`native_decide`. The interface generator checks exact source synchronization,
including the definitions and theorem headers. An independent audit found and
corrected one omitted attributed helper theorem before packaging.

**Lean was not compiled, elaborated, or kernel-checked.** The official Comparator,
NanoDa and executable axiom audit were not run. Source review and the checks below
do not imply that Lean accepts the files. No human peer review or external
Palomar submission is claimed.

## Independent exact computations

The literal-merge checker does not use the anchor recurrence as its enumeration
oracle. It enumerates original column merges and computes actual ending row
partitions. Its report is `checks/results.json`:

| Check | Completed cases |
| --- | ---: |
| Profile pairs for the exact-count identity | 8,256 |
| Literal column merges for those pairs | 364,480 |
| Explicit sentinel and empty-row boundary cases | 6 |
| Profiles checked against gap/window bounds | 784 |
| Prefix gap caps | 3,408 |
| Window-plus-tail caps | 9,200 |
| Sharp bounded-gap pairs | 36 |
| Additional literal merges for sharpness | 24,306 |

The separate exact-rational probability checker recorded in
`checks/moment-results.txt` passed 144 normalized finite-window laws, 3,024 exact
joint-tail cases, 576 subset expansions, 576 moment inequalities, 17,028
last-column/window bridges, and 640 dyadic certificates.

The executable example `checks/example-bounds.json` was independently checked:
the two five-row staircase profiles give 36 prefix pairs, maximum raw count
1,683, total raw count 4,494, and squared-count sum 4,019,820. These are state
budgets, not measured alignment runtimes. All finite checks support the proof
design; they are not proofs of the unrestricted statements.

## Manuscript and package

LaTeX builds the five-page manuscript. All five rendered pages were visually
inspected, and the final build has no overfull boxes or undefined references.

`checks/package.py` validates the v0.4 metadata schema, the ordered target list,
the pinned Lean/Mathlib version, the lock-file project identity, the PDF, and
source replay. It builds a deterministic archive with a SHA-256 manifest.
`--check` verifies exact payload bytes, source hashes and archive integrity.
The corresponding checksum is `submission.sha256`.

Reproduce the non-Lean checks with:

```sh
python3 checks/verify_shapes.py
python3 checks/moment_verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
```
