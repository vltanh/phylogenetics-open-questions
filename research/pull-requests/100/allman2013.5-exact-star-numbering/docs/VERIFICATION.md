# Verification record

Date: 2026-11-29. **The Lean sources are an uncompiled, source-reviewed proof draft.**
The completed checks below do not constitute Lean elaboration or kernel verification.

## Completed exact checks

`python3 checks/verify.py` passed using Python's standard library and exact rational
arithmetic. Its full machine-readable receipt is `checks/verification.json`.

| Check | Completed scope |
|---|---:|
| Literal rooted quartet topologies | 15 |
| Recursive UPGMA profile evaluations across all 13 refined representative cells | 2,925 |
| Canonical target probabilities compared with the Lean source coefficient tables | 5,850 |
| MSC gene-law polynomial entries regenerated from finite ancestral-merger events | 30 |
| Complete two-locus accuracy polynomials checked symbolically against Lean source | 14 |
| Positive endpoint-certificate polynomial identities | 3 |
| MRCA depth checks over all 24 taxon permutations | 2,160 |
| Nonzero unordered-profile terms in the iid caterpillar gain certificate | 8 |
| Two-locus caterpillar gain at `X=Y=1/2` | `149/20736` |
| Three-locus balanced gain at `X=Y=1/2` | `-3619/93312` |

The checker compares literal-tree MRCA distances with a recursive UPGMA implementation
that chooses among minimum cluster pairs at each merge. It parses the actual Lean
probability, coefficient, and risk definitions; it does not merely compare two copies
of a supplied final polynomial. It verifies the full set of possible affine comparison
roots in `(0,1)` and all profilewise balanced-mixture identities. The all-real-parameter
cell and positivity arguments are source-reviewed mathematical proof drafts.

The practical `mixture_output` callable and both documented CLI examples were run.
All displayed probabilities and the three-locus failure use exact fractions.

## Completed static checks

`checks/static_check.py --schema /path/to/v0.4.schema.json` passed. Its receipt is
`checks/static-verification.json`. The checks establish:

- Byte-for-byte equality of the shared canonical definitions in `Defs.lean` and
  the independent Challenge.
- Equality of all **20** theorem statements in the library, Challenge, and Solution,
  after removal of comments and normalization of whitespace.
- A Challenge that imports only Mathlib, with exactly 20 deliberate target placeholders.
- No `sorry`, `admit`, `sorryAx`, custom `axiom`, `native_decide`, or `unsafe` source
  tokens in the six proof-library modules or Solution; no admitted definitions.
- Exact agreement of the comparator target list, metadata alignment, and theorem map
  target inventory; complete module imports and target coverage in the supplied Audit.
- The Lean toolchain and Mathlib commit pins in the manifest.
- Successful validation of `formalization.yaml` against the official v0.4 JSON schema.

`lean/scripts/sync_challenge_defs.py --check` also passed independently.

Pinned Lean: `leanprover/lean4:v4.37.0-rc1`.
Pinned Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Official schema:
[`v0.4.schema.json`](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json).
Schema SHA-256: `69377af4b43a5eadc5525b43567b2ebf78f03864edb77d9b05ed10a9e497201c`.

## Manuscript and independent review

The final PDF has seven pages. Two final LaTeX passes completed with no undefined
references or overfull boxes. All pages were rendered to images and visually inspected;
the optimizer theorem heading stays with its table, formulas and certificates are legible,
and the correspondence table fits the page.

The parent research agent independently checked the finite gene laws and principal
risk gain, reviewed affine-cell coverage and tie probabilities, and reviewed the
manuscript. A separate R* research agent reviewed the finite event construction,
UPGMA kernels, positivity arguments, cell and mixture proofs, and paper correspondence.
The explicit pointwise numbering-cell interface was added in response to that review.
These are agent reviews, not human peer review or a novelty certification.

## Not executed or asserted

Lean compilation, kernel checking, the supplied axiom/dependency audit, Comparator,
and NanoDa were not run. Their future execution commands are in `SUBMISSION.md`.
The package does not claim external submission, registry acceptance, or original-author
endorsement. The continuous-time MSC probability space and exponential waiting-time
derivation are model background; the finite event experiment is formalized in source.
The Python procedure is not extracted verified code.
