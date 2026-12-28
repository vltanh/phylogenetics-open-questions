# Claimed · Literature · Five equality patterns for neighbourhood walks

Neyman asked for triplet pattern probabilities when each state can jump only to prescribed neighbours. Felsenstein’s pruning algorithm computes the forward probabilities from specified finite transition matrices. This package evaluates all five of Neyman’s categories together and proves what they identify. [Neyman, pp. 24–25](https://doi.org/10.1016/B978-0-12-307550-5.50005-8) · [Felsenstein](https://doi.org/10.1007/BF01734359)

- **The outgroup is identifiable from one resolved triplet law.** For any finite directed neighbourhood with constant positive exit rate, the sister-match probability strictly exceeds either cross-match probability. A conditional variance identity gives the difference for any initial distribution.
- **The neighbourhood graph can remain ambiguous.** For symmetric generators with a uniform root, a two-index spectral table determines exactly when two models agree at every pair of split times. The rook and Shrikhande graphs share all five probabilities despite being nonisomorphic.
- **Independent complete coordinate graphs are identifiable within that class.** A calibrated pair-match curve recovers the number of coordinates, every alphabet size, and all substitution rates up to reordering. It permits coincident rates and arbitrary ratios. Finitely many exact equally spaced probabilities suffice, with a first-singular-Hankel stopping rule. This inverse requires access to multiple calibrated path durations.

[Manuscript](docs/paper.pdf) · [LaTeX](docs/paper.tex)

## Reproduction

Run `python3 checks/verify.py`. The code calculates directed-walk probabilities with a uniformization truncation bound. Exact checks cover the conditional variance, the 16-vertex graph witness, and a five-atom Hankel reconstruction from 11 exact observations. Floating-point examples compare the coordinate-product and direct transition models. [Implementation](checks/neighbour.py) · [Tests](checks/verify.py)

## Lean proofs

Lean verifies the [five-cell calculation, strict outgroup criterion, and truncation bound](lean/NeighbourWalk/Markov.lean), the [spectral-table equivalence](lean/NeighbourWalk/Spectral.lean), the [rook and Shrikhande example](lean/NeighbourWalk/Graphs.lean), the [coordinate product law](lean/NeighbourWalk/Coordinates.lean), and [recovery from exact pair-match observations](lean/NeighbourWalk/Recovery.lean). The spectral theorem supplies the finite heat-kernel expansion assumed in the Lean equivalence. The manuscript gives the operation count and derives the coordinate kernels from Poisson jumps.

Run `lake build` from `lean/` with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 19 targets. The [source archive](submission.zip) includes the manuscript, proofs, and executable examples. [Formalization metadata](lean/palomar/NeighbourWalk/formalization.yaml)
