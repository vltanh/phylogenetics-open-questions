# Exact order-preserving submatrices with deletion budgets

Gramm asked which parameters allow an exact strict order-preserving submatrix (OPSM) algorithm. Trapp and Prokopyev had already answered this for either input dimension, and Humrich et al. developed a mixed-integer algorithm for the input-column parameter. This package adds an exact algorithm taking a row-deletion and a column-deletion budget. Either budget alone is W[1]-hard, even when disagreements occur only inside disjoint adjacent column pairs. A second solver on that class exploits small vertex covers of the bipartite conflict graphs. The input entries can be tied.

Read the [paper](docs/paper.pdf), [TeX source](docs/paper.tex), or [source review and Lean bridge](docs/REPORT.md). The [Python solvers](checks/opsm.py) return explicit rows and ordered columns. From this directory run `python -B checks/verify.py` to reproduce the numerical checks.

The [Lean project](lean/) and [standalone Palomar source archive](submission.zip) contain five unfinished proof targets. The archive has the Lean project at its root. The manuscript supplies the proofs. No Lean, kernel or Comparator check has run.

Formal Phylogenetics supplied the question. The-Anh Vu-Le directed the catalogue research. OpenAI Codex compared the sources, developed the deletion-budget reductions and exact solvers, and prepared and checked these artifacts. Earlier mathematical contributions remain credited to the cited authors.
