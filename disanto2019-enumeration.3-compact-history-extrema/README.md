# Caterpillars uniquely maximize compact coalescent histories

Research draft for **`disanto2019-enumeration.3`** (Disanto–Rosenberg, 2019).

For every rooted binary tree with `n ≥ 2` leaves, the matching compact-history
count satisfies `c(T) ≤ C_(n−1)`, with equality **exactly for caterpillars**.
For `n ≥ 4`, the largest noncaterpillar count, hence the second-largest distinct
count, is exactly `C_(n−1) − C_(n−3)`. A balanced four-leaf core with pendant
leaves successively added above it attains this value for every size.

This settles the **maximum half** of the source question. The minimizing tree
and the classification of every shape attaining the second-largest count remain open.

- [Paper (PDF)](docs/paper.pdf) · [LaTeX](docs/paper.tex)
- [Lean definitions](lean/CompactExtrema/Defs.lean) · [maximum proof](lean/CompactExtrema/Main.lean)
- [Uniform gap](lean/CompactExtrema/Gap.lean) · [sharpness](lean/CompactExtrema/Sharp.lean)
- [Proof correspondence](THEOREM_MAP.md) · [source and attempt audit](RESEARCH.md)
- [Verification record](VERIFICATION.md) · [Palomar archive](submission.zip)

## Status and mathematical boundary

The paper and Lean source were reviewed for matching definitions, statements and
arguments. The Lean project is an **uncompiled draft**: no kernel, Comparator,
NanoDa or Palomar acceptance is claimed. The library and Solution contain no
`sorry`, `admit` or added axioms. Challenge placeholders are intentional.

The representation of compact histories by subtree-capacity vectors is the
published Corollary 7 of Disanto–Rosenberg. Catalan numbers are defined in Lean
by the standard prefix-composition cardinality; the classical binomial closed
form is cited background. Every new numbered lemma and theorem in the paper has
an explicit Lean counterpart. The formal model uses actual inductive binary trees.

## Checks and reproduction

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Exact checks cover 850 shapes (1–12 taxa), 341,446 direct labelings through nine
taxa, 838 missing-label witnesses, 1,094 injected Catalan examples, and 35 sizes
of the sharp balanced-core construction. See [recorded counts](checks/results.json).

Future machine verification, **not performed in this draft**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CompactExtrema/comparator.json
```

## Palomar

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.
The independent Challenge imports only Mathlib and copies the definitions
byte-for-byte. The Solution proves the same six submitted statements from the
library. The project path is
`disanto2019-enumeration.3-compact-history-extrema/lean`;
metadata is in `lean/palomar/CompactExtrema/formalization.yaml`.

The archive is prepared for submission and has **not been submitted**. Regenerate it
with `python3 checks/package.py`; it excludes build products and records source
hashes in `submission-manifest.json`. Lean and Mathlib are pinned at
`v4.37.0-rc1`, with exact dependency commits in the manifest.
