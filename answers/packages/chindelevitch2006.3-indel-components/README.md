# Decomposing affine indel parsimony by alignment cuts

The interaction between alignment blocks consists of credits for directional openings paid on both sides. These credits characterize additive cuts, bound the loss from ordinary independent block minimization, and give an exact algorithm parameterized by the positive-cost opening flags that vary on both sides. A binary-tree family admits a column cut crossed by the original dependency graph. [Original formulation, Sections 3, 8 and 10](https://doi.org/10.1142/S0219720006002168)

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Sources](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Exact solver](checks/solver.py), [exhaustive optima](checks/verify.py) and [cut flag oracle](checks/oracle.py)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone archive](submission/palomar-source.tar.gz)

The solver accepts a directed rooted tree, binary observed columns in increasing leaf-index order, and nonnegative integer or rational costs for each edge. For compressed runs, pass a positive integer multiplicity for every column. The return value includes the optimum, a labeling for each input column, and the live flag count at each cut.

~~~sh
python -B checks/verify.py
python -B checks/oracle.py
python -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
~~~
