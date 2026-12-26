# Strict component joins for local sequence annealing

A local join adds an order relation between two weak components while preserving the columns and expected-accuracy score. This package gives the exact row-order tests for joins and column merges. When candidate connectors form an oriented component forest, forbidden directed paths characterize the legal batches. A minimum multicut and matching path packing certify the maximum retained weight.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and formalization scope](SOURCE_AUDIT.md)
- [Synthetic checks](checks/verify.py) and [independent regression checks](checks/independent.py)
- [Lean proof project](lean/) and [standalone archive](submission/palomar-submission.tar.gz)

Run `python -B checks/verify.py` and `python -B checks/independent.py` from the package directory. The reference circulation uses exact rational cycle canceling. The manuscript's polynomial bound uses a polynomial minimum-cost-flow algorithm. The implementation uses legal greedy insertion for candidates outside the forest case.

From `lean/` in the extracted archive, run `lake build`, `lake env lean Audit.lean` and `lake env lake comparator --config=palomar/LocalJoins/comparator.json`. The proof project verifies the finite order, forest, path-packing and literal-choice statements.

Ariel S. Schwartz posed the local alignment question. The-Anh Vu-Le directed the research.
