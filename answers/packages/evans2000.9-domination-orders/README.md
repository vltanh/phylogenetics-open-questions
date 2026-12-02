# Path-event and broadcast-channel domination of rooted trees

This package answers [evans2000.9](../../../questions/evans2000.9.json), the comparison asked in §9, p. 431 of [Evans, Kenyon, Peres and Schulman (2000)](https://doi.org/10.1214/aoap/1019487349). Their Theorem 6.1 compares two root-to-leaf binary experiments by one stochastic kernel valid for both root spins. Reference [30] compares single-path hit events at every level for every common iid real-label law and Borel set. [Pemantle and Peres (1994), Definition 1](https://arxiv.org/abs/math/0404044).

The orders do not imply each other. Two four-leaf trees whose leaves all have depth two are ordered by path events and have incomparable binary experiments at every common flip probability in $(0,1/2)$. The reverse implication fails simultaneously at all common rates for two trees with equal height and leaf count. A second reverse example has all eight leaves at depth two and common flip probability $1/4$. The two orders both rank the stringy tree above its original finite tree, even at mixed leaf depths. The published inputs for the common comparison are the 1994 Theorem 1 and the 2000 Theorem 6.1.

Exact-ID and semantic searches over the repository and pull requests in all states turned up no earlier contribution on this comparison. Primary-source searches identified the original two papers and Blackwell's finite comparison theorem. The draft provides separate proofs of the two failed implications.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact arithmetic check](checks/verify.py) uses Python 3.10 or later and the standard library. It tests the symbolic hinge formulas on rational rates, checks the full fourteen-knot comparison by two independent enumerations, and evaluates a direct path-event witness.
- [Lean draft and proof inventory](LEAN.md) and [standalone Palomar source archive](palomar-source.zip) with its [SHA-256](palomar-source.zip.sha256).

William Evans, Claire Kenyon, Yuval Peres and Leonard J. Schulman posed the question. Robin Pemantle and Yuval Peres developed the path criterion, and David Blackwell developed the comparison of experiments. The-Anh Vu-Le directed the research. OpenAI Codex developed and checked the examples and drafted the manuscript and Lean statements.
