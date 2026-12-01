# Extremal level-width increases in rooted tree shapes

This package studies fischer2023-balance.50 from *Tree Balance Indices*, Section 23.6. The manuscript proves a binary threshold for each positive even increase, characterizes all binary maximizers, gives a two-coordinate symmetric recursion, and counts arbitrary-degree minimizers by a finite cycle-index sum.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Evidence, limitations and proof status](docs/REPORT.md)
- [Lean definitions](lean/WidthExtrema/Defs.lean) and [theorem draft](lean/WidthExtrema/Main.lean)
- [Standalone Palomar bundle](lean/palomar/WidthExtrema/formalization.yaml)

Run `python3 checks/verify.py` for the exact finite checks. Lean compilation was deferred. Nine implementation proofs contain explicit holes.
