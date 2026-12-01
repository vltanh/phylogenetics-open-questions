# Deletion parameters for strictly order-preserving submatrices

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and Lean audit](docs/REPORT.md)

**Literature and Claimed** for `gramm2003-consensus.31`. Humrich, Gärtner and Garriga gave an exact algorithm parameterized by the total number of input columns. The paper here gives an exact search with row and column deletion budgets, a polynomial kernel, and W[1]-hardness when either budget alone is the parameter. The reductions already work on rows formed by disjoint adjacent swaps in the same baseline ordering. [Published algorithm, Sections III.C–D](https://doi.org/10.1109/ICDM.2011.10)

The [Python solver](checks/opsm.py) accepts a nonempty rectangular matrix and two deletion budgets. It returns the retained rows and an admissible column order, or `None`. The kernel returns the original identifiers that must be kept in the reduced instance. The two graph constructors reproduce the hardness instances. Run `python3 -B checks/check.py` to repeat the finite checks.

The standalone source includes this manuscript, checks and the pinned Lake project under `lean/`. Five Lean target proofs are unfinished. Compilation and Comparator were deferred.
