# Palomar package

Project path:

`drafts/blelloch2006.2-branching-literature-resolution/lean`

Challenge and Solution namespace: `BranchingTradeoffChallenge`.
There are **11 targets**, all listed in
`lean/palomar/BranchingTradeoff/comparator.json` and the v0.4 metadata beside it.
`checks/theorem-map.json` supplies their paper correspondence.

All 11 Solution targets passed the pinned build and standard axiom audit.

## Local preparation

```sh
python3 checks/verify.py
python3 checks/package.py --allow-missing-pdf
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ..
python3 checks/package.py
```

The flag permits an explicitly incomplete source checkpoint before rendering;
the final archive is built without it. Archive timestamps are fixed, and the
SHA-256 file and per-file manifest are generated alongside the archive.

## Reproduce the Lean build

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BranchingTradeoff/comparator.json
```

The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`.
All 11 Solution targets depend only on that standard set. The Challenge
imports the canonical definitions and contains the intended placeholders.
Comparator and NanoDa remain pending.

## Attribution and scope

The original question was resolved by Sridhar et al. (2007), not by this package.
The new draft analyzes a fully specified recurrence and its maximal envelope.
The original algorithm's correctness and input-size cost model are outside the
formal development. No phylogenetic worst-case lower bound is claimed.
