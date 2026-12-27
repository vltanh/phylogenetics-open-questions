# The common order of multifurcating Colijn and Plazzotta ranks

The two fixed-cap ranks induce the same order on unary-free rooted tree shapes. Each fixed cap gives a unique binary caterpillar maximum and a unique recursively balanced minimum. The common order over all arities has ordinal type `ε₀`. [Manuscript](docs/paper.pdf)

The `rank_forest(children)` function in [multifurcating.py](checks/multifurcating.py) compares a forest from child-before-parent adjacency lists. Run `python checks/multifurcating.py` for exact rank and order comparisons. The verification report specifies the admissibility, computation and ordinal conclusions checked in Lean. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)
