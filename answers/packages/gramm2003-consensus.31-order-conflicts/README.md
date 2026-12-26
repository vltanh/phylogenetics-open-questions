# Exact order-preserving submatrices with deletion budgets

Strict order-preserving submatrix (OPSM) asks for prescribed numbers of rows and columns that share a strictly increasing column order. This manuscript gives an exact witness algorithm with separate row and column deletion budgets. Either budget alone is W[1]-hard even when all row disagreements are confined to disjoint adjacent column pairs. For matrices whose disputed pairs form a matching, another exact solver uses a vertex cover of the bipartite row–pair graph. Input ties are permitted. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

Trapp and Prokopyev give exact algorithms parameterized by either input dimension. Humrich, Gärtner and Garriga also give a mixed-integer algorithm parameterized by input width. [Trapp and Prokopyev, Propositions 1–2](https://doi.org/10.1287/ijoc.1090.0358) · [Humrich et al.](https://doi.org/10.1109/ICDM.2011.10)

`python -B checks/verify.py` runs the executable comparisons. The [Lean project](lean/) and [standalone source archive](submission.zip) establish the exact scan specification for strictly increasing rows and the bound on recursive visits. The full decision equivalence, both Clique reductions and the cover characterization are in the manuscript and stated in `OrderConflicts.OpenGoals`. [Source correspondence](docs/REPORT.md)
