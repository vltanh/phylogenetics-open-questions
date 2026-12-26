# Degree-profile enumeration of multifurcating tree-child networks

**Claimed** for `chang2024.3`. The paper counts networks with labelled leaves, arbitrary tree branching, and any prescribed multiset of reticulation indegrees. It covers both unary and branching reticulations. For each fixed profile the count grows as a specified power of the number of leaves times the ordinary tree count. At fixed excess indegree almost all networks have only indegree-two reticulations. The weighted reticulation-visible asymptotic of `chang2024.2` is a separate question.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Theorem and verification report](docs/REPORT.md) and [sources](docs/CREDITS.md)
- [Python counter](checks/count.py) and [independent adjacency enumeration](checks/verify.py)
- [Lean definitions](lean/MultifurcatingCounts/Defs.lean), [theorem statements](lean/MultifurcatingCounts/Results.lean), and [Palomar sources](lean/palomar/MultifurcatingCounts)

From the package root, run `python checks/verify.py`. For the full branching model with one indegree-two and one indegree-three reticulation on three labels, calling `count(3,(2,3),mixed=True)` returns 474. The Lean proof of `home_bound` verifies the need for a distinct home leaf for the root and each reticulation. The coefficient recurrence, exact matrix sum, and asymptotic statements retain proof placeholders. The [proof audit](lean/scripts/AuditHomeBound.lean) and [scoped comparator](lean/palomar/MultifurcatingCounts/comparator-home-bound.json) cover the home-leaf bound.
