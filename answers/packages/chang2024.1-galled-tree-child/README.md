# Counting galled tree-child networks

**Literature** for `chang2024.1`. Chang, Fuchs and Yu answered the announced enumeration problem. Their Proposition 15 gives exact counts, Theorem 24 gives the leading asymptotic at each fixed reticulation count and Theorem 6 gives the leading asymptotic summed over all reticulation counts. [AofA 2024 paper](https://doi.org/10.4230/LIPIcs.AofA.2024.8)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/CREDITS.md) and [verification report](docs/REPORT.md)
- [Integer coefficient counter](checks/count.py) and [independent DAG checker](checks/verify.py)
- [Lean graph bounds](lean/GalledTreeChild/Bounds.lean) and [coefficient support](lean/GalledTreeChild/Coefficients.lean)

Run `python checks/verify.py` from the package root. The implementation reproduces the published totals and agrees with direct DAG enumeration through four leaves.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. Lean proves that the reticulation count is less than the leaf count in every binary tree-child graph. It also verifies that the graph count and coefficient formula both vanish at and above that threshold. The [draft targets](lean/GalledTreeChild/Results.lean) cover the feasible coefficients, attainment and the asymptotic equivalents.
