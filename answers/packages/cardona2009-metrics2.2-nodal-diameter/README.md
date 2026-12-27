# The diameter of the split nodal distance on binary phylogenetic trees

For a nonempty set of $n$ leaf labels, the ordered split Manhattan distance has diameter $(n^3-7n+6)/3$ on rooted binary phylogenetic trees with unit branch lengths. For $n\ge2$, the maximizing pairs are precisely the rooted caterpillars whose leaf orders can be chosen to be reverses. The question uses the ordered common-ancestor path lengths from Corollary 2 of Cardona, Llabrés, Rosselló and Valiente. [Original paper](https://doi.org/10.1109/TCBB.2008.127)

Lean verifies the split-threshold bound, the suppression identity, the overlap identity and bound, and the exact cubic upper bound for arbitrary valid labelled trees. The [manuscript](docs/paper.pdf) proves attainment and identifies every maximizing pair. The [Python check](checks/verify.py) compares the formula and equality cases with exhaustive tree enumeration. Its [output](checks/results.json) records the scope and results of the run.

[TeX](docs/paper.tex) · [Proof scope](docs/CREDITS.md) · [Standalone source](palomar-source.tar.gz) · [Comparator](lean/palomar/NodalDiameter/comparator.json)
