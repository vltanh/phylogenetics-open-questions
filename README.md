# Combining multifurcating trees with few coupled cluster requirements

**Partial** for `bordewich2020.10`. For rooted trees on a common taxon set, soft display means that one switching refines the entire tree. The number of trees with two or more undominated cluster requirements, together with total reticulation budget, gives a constructive FPT algorithm. Here an undominated tree is one whose complete set of proper nonsingleton clusters is maximal among the input rows. The bound permits arbitrarily many single-cluster inputs and unbounded outdegree. A second reduction handles profiles with at least 2^k−1 distinct binary anchors. FPT in k alone for all profiles remains open.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Checks and theorem audit](docs/REPORT.md) and [sources](docs/CREDITS.md)
- [Lean definitions](lean/CoupledClusters/Defs.lean), [theorem statements](lean/CoupledClusters/Results.lean), and [Palomar source](lean/palomar/CoupledClusters)
- [Finite component solver](checks/components.py) and [independent DAG comparison](checks/verify.py)

Run `python checks/verify.py` from the package root. The program enumerates home assignments for small instances. The FPT proof selects them by bounded-treewidth model checking. Eight draft Lean proofs remain open. Lean compilation was deferred as requested.
