# Verification record

Date: 29 November 2026, user timezone. Catalogue status: **Partial**.

## Mathematical and source review

The coordinating agent and separate research agents reviewed the stochastic
positivity proof, explicit lifts, internal-edge uniqueness, both rate-gap
identities and their equality case, and the full semi-directed model correction.
The finite-path construction received a separate source and mathematical review.
The generic graph application was checked against Sullivant's attachment-marginal
argument and restricted to actual root two-blobs with two boundary edges.

No Lean process was run. There has been no elaboration, kernel replay, runtime
axiom inspection, Comparator/NanoDa execution, or external Palomar submission.
These are complete, source-reviewed proof drafts. The finite tests below are
independent supporting evidence, not a substitute for the symbolic arguments.

## Reproducible exact checks

`python checks/verify.py` uses `fractions.Fraction` throughout and a fixed random
seed for varied exact fixtures. Its complete output is in `checks/results.json`.

| Check | Coverage |
| --- | ---: |
| Concrete undirected candidate root edges | 7 |
| Admissible channel grid | 98 |
| All ordered grid products | 9,604 |
| Diamond constructive lifts | 139 |
| Generic finite-path lifts | 139 |
| Rooted-refinement networks | 240 |
| Their full Fourier coordinates | 61,440 |
| Their internal-edge ratio identities | 720 |
| Full semi-directed networks, including a nonsplittable center | 81 |
| Their full Fourier coordinates | 20,736 |
| Their internal-edge ratio identities | 243 |
| Independently pruned rooted ordinary-state laws / patterns | 4 / 1,024 |
| Independently pruned semi-directed ordinary-state laws / patterns | 2 / 512 |

Both rational witness quartet laws are normalized and strictly positive, with
minimum probabilities `33/20480` and `7/4096`. Their ordinary laws are transformed
independently and compared with all Fourier coordinates. The zero-entry witness
is not represented as a product of two admissible root-arm channels in the
semi-directed checker.

## Source and package gates

- All 30 Challenge/Solution target headers and canonical definitions agree with
  the proof library under deterministic regeneration.
  The extractor preserves assignments inside record updates; regression fixtures
  cover those updates, binder defaults, nested terms, comments and strings.
- Static scans find no proof admissions or custom axioms in the library/Solution.
  The Challenge contains exactly 30 intentional target holes and imports only Mathlib.
- Metadata validates offline against the bundled official standalone v0.4 schema;
  its alignment list equals the actual target list.
- Lean and Mathlib are pinned to `v4.37.0-rc1`; Mathlib's exact commit is
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Lake project name matches the directory.
- The final eight-page PDF was rendered and visually inspected page by page.
  Its final LaTeX build has no overfull, underfull or unresolved-reference warnings.
- `checks/package.py` writes a deterministic archive, a per-file SHA-256 manifest,
  and an archive checksum, and verifies every archived byte against the directory.

The PR records the immutable head, final archive digest and remote tree check.
`docs/COVERAGE.md` records exactly which model interpretations are cited background.
