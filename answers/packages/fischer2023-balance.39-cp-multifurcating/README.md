# The common order of multifurcating Colijn–Plazzotta ranks

Question `fischer2023-balance.39`. Both cited fixed-arity rankings give the same ordering on the survey's non-unary rooted trees. The manuscript identifies the extremal tree shapes and values, proves the imbalance-index criteria and describes the obstruction to a single global integer rank. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and check report](docs/REPORT.md) · [Credits](docs/CREDITS.md).

The standard-library function `rank_forest(children)` in [multifurcating.py](checks/multifurcating.py) computes compact identifiers that compare every pair of vertices in one or more trees. Supply child-before-parent adjacency lists and run `python checks/multifurcating.py` for the exact checks. Ten Lean implementation proofs remain open. Compilation is deferred.
