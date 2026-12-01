# A finite determinant for phylogenetic tree height

The package answers fischer2023-balance.47 in *Tree Balance Indices*, Section 23.4, p. 292. For each leaf count the probability generating polynomial and the two requested moments have direct determinant and adjugate formulas. A separate implementation uses classical height-cutoff polynomials and exact integer squaring.

- [PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit and proof status](docs/REPORT.md)
- [Integer algorithm](checks/height.py) and [independent exact checks](checks/verify.py)
- [Lean statements](lean/HeightMoments/Main.lean) and [Palomar metadata](lean/palomar/HeightMoments/formalization.yaml)

Run `python3 checks/verify.py` for the small exhaustive checks. Lean compilation was deferred. All ten implementation proofs contain explicit holes.
