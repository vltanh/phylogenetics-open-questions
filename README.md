# Counting extremizers of the Fusco–Cronk indices

This package answers fischer2023-balance.32 in Chapter 17 of *Tree Balance Indices*. A quadratic integer algorithm computes the numbers of unlabelled arbitrary-degree shapes attaining each requested extremum, including the exceptional corrected-mean maxima at four and six leaves.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparisons and checks](docs/REPORT.md)
- [Counting algorithm](checks/count.py) and [verification](checks/verify.py)
- [Lean statements](lean/IExtrema/Main.lean) and [Palomar manifest](lean/palomar/IExtrema/formalization.yaml)

Run `python3 checks/verify.py`. Lean compilation was deferred. Eight implementation proofs are unfinished.
