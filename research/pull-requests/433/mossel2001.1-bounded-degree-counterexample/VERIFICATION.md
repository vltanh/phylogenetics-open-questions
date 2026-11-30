# Verification record

## Completed checks

The following checks were completed in the preparation environment:

1. **Mathematical source review.** The originating agent checked the finite-law
   inequalities, reset-channel composition, arbitrary-correlated-head mixture,
   level growth, branching-number argument and exact budget recurrence.
   A separate coordinating agent reviewed the complete manuscript and source
   chain and reported no mathematical flaw in its initial review.
2. **Pinned API review.** Lean statements and tactic arguments were checked
   against Mathlib source at
   `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the revision pinned by the supplied
   reference layout. This is a source review, not an elaboration result.
3. **Exact computational checks.** `checks/verify.py` uses Python's standard
   library and rational arithmetic to check reset composition and row
   normalization; the one-coordinate chi-square identity; arbitrary-correlated
   finite head laws; the stage-count inequalities and decay recurrence; and the
   exact inequality `16^16 (3/5)^90 < 1`. Its output is saved in
   `checks/results.json`.
4. **Package checks.** The shared definitions match exactly. The six Challenge
   and Solution theorem signatures match. The proof library and Solution contain
   no `sorry`, `admit`, `axiom` or `unsafe` declarations. The independent Challenge
   has exactly six intentional proof stubs.
5. **Manuscript.** The LaTeX manuscript was built as a PDF. Visual inspection is
   recorded in the final preparation notes below.
6. **Registry schema and archive.** The metadata passes the official v0.4 schema
   with zero errors. The self-contained ZIP is checked by CRC and per-file
   SHA-256, with an archive checksum and contents manifest. These checks do not
   execute Lean or establish Palomar acceptance.

## Explicitly not run

No Lean compilation, axiom-dependency audit, Palomar comparator or NanoDa check
was run. The user requested a verified draft without compilation, so this
package reports source review and exact checks rather than kernel verification.
Absence of textual proof holes is not proof of successful elaboration.

The comparator configuration permits only `propext`, `Quot.sound` and
`Classical.choice`, and `scripts/Audit.lean` names every submitted declaration.
These are verification inputs awaiting execution, not evidence that an audit
has passed. The pinned toolchain/dependency files are copied from the requested
reference project, with only project naming changed.

## Formal correspondence and boundary

The formal definitions are concrete finite real probability laws. `chain` is
the iterated reset channel. `pipeObservation` is a finite mixture of product
path kernels. The proof derives Hellinger tensorization, a squared-L1 mixture
bound, the reset semigroup and chi-square identity, the terminal-path bound,
and total-variation contraction. No abstract statistical envelope is assumed.

Every numbered finite-probability assertion and every stage-count/decay
assertion has the declaration mapping in the manuscript and README. In
particular, Theorem 3.3's Lean statement has the same arbitrary head laws and
the same full range `0 ≤ λ ≤ 3/5` as the paper.

The formal graph interface consists of explicit level and stage counts.
The paper's standard interpretation of an equal unit flow and endpoint cutsets
as branching number is not a separate Mathlib graph formalization. The
application to root-conditioned broadcast head laws and to Mossel's published
regular-tree reconstruction results is described in prose. These background
applications are not encoded as axioms, and their status is disclosed in the
manuscript and registry metadata.

## Reproducible commands

Completed source/exact checks:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

Future kernel checks, from `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BurstPipes/comparator.json
```

For a conventional TeX installation, rebuild the paper with `latexmk -pdf
paper.tex` in `docs/`. The preparation environment used an equivalent local
pdfLaTeX format and distro search paths because its installed `pdflatex` format
registration was incomplete. The source is ordinary portable LaTeX.

## Final preparation notes

- Exact/check-package output: `checks/results.json`.
- Mathematical status: **Claimed**; external independent review pending.
- Formal verification status: **source-reviewed draft, uncompiled**.
- PDF visual review: all six pages inspected after rendering with Poppler;
  equations, theorem statements, the correspondence table and references are
  legible and unclipped.
