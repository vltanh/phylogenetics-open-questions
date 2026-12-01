# Claimed · Literature · Five equality patterns for neighbourhood walks

Neyman asked for triplet pattern probabilities when each state can jump only to prescribed neighbours. Felsenstein’s pruning algorithm computes the forward probabilities from specified finite transition matrices. This package evaluates all five of Neyman’s categories together and proves what they identify. [Neyman, pp. 24–25](https://doi.org/10.1016/B978-0-12-307550-5.50005-8) · [Felsenstein](https://doi.org/10.1007/BF01734359)

- **The outgroup is identifiable from one resolved triplet law.** For any finite directed neighbourhood with constant positive exit rate, the sister-match probability strictly exceeds either cross-match probability. A conditional variance identity gives the difference for any initial distribution.
- **The neighbourhood graph can remain ambiguous.** For symmetric generators with a uniform root, a two-index spectral table determines exactly when two models agree at every pair of split times. The rook and Shrikhande graphs share all five probabilities despite being nonisomorphic.
- **Independent complete coordinate graphs are identifiable within that class.** A calibrated pair-match curve recovers the number of coordinates, every alphabet size, and all substitution rates up to reordering. It permits coincident rates and arbitrary ratios. Finitely many exact equally spaced probabilities suffice, with a first-singular-Hankel stopping rule. This inverse requires access to multiple calibrated path durations.

[Manuscript](docs/paper.pdf) · [LaTeX](docs/paper.tex)

## Reproduction

Run `python3 checks/verify.py`. The code calculates directed-walk probabilities with a uniformization truncation bound. Exact checks cover the conditional variance, the 16-vertex graph witness, and a five-atom Hankel reconstruction from 11 exact observations. Floating-point examples compare the coordinate-product and direct transition models. [Implementation](checks/neighbour.py) · [Tests](checks/verify.py)

The standalone package is `packages/neyman1971.10`, with project root `lean`. Its **19 uncompiled Lean targets have nine direct implementation proof holes**. [Audit](docs/REPORT.md) · [Metadata](lean/palomar/NeighbourWalk/formalization.yaml)
