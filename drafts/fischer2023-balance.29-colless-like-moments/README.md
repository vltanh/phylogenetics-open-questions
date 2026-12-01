# Finite Colless-like moments and a uniform variance bound

This package covers fischer2023-balance.29 in *Tree Balance Indices*, Chapter 16, p. 175. Martínez Coronado’s Lemma 1.31 resolves the original finite expectation and variance questions after the binary subtree-size reduction. The accompanying paper gives clade-sum formulas, explicit four-tip lower bounds, a complete variance degeneracy criterion, and the optimal exact dissimilarity query count.

- [PDF manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Attributions, hypotheses and checks](docs/REPORT.md)
- [Exact algorithm](checks/moments.py) and [independent enumeration](checks/verify.py)
- [Lean statements](lean/CollessMoments/Main.lean) and [standalone Palomar manifest](lean/palomar/CollessMoments/formalization.yaml)

Run `python3 checks/verify.py` to reproduce the finite checks. Lean compilation was deferred, with eleven implementation proofs unfinished.
