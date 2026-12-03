# Decomposing affine indel parsimony by alignment cuts

For question chindelevitch2006.3, the draft derives the interaction between blocks in the original edge-dependent asymmetric affine Indel Parsimony Problem. It characterizes independent cuts, bounds the loss from dropping cut credits, and gives an exact algorithm exponential only in the maximum number of positive-cost flags that vary on both sides of a cut. A binary-tree family separates the new cut rule from the dependency graph in the original paper. A four-leaf example shows that independent optimization with ordinary block costs can fail even when modified block costs add. [Original formulation, Sections 3, 8 and 10](https://doi.org/10.1142/S0219720006002168)

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Prior work and model comparison](docs/SOURCES.md)
- [Exact solver](checks/solver.py) and [exhaustive finite checks](checks/verify.py)
- [Lean draft scope](docs/FORMAL_SCOPE.md) and [standalone Palomar source](submission/palomar-source.tar.gz)
- [Credits](docs/CREDITS.md)

Run the finite checks with Python 3.10 or later. The solver takes a directed rooted tree, observed binary columns in increasing leaf-index order, and nonnegative costs per edge. It returns the optimum, a full labeled reconstruction and the live flag count at every cut.

~~~sh
python -B checks/verify.py
python -B checks/package.py --check
~~~

The Lean draft has eleven unfinished proofs. Compilation and Comparator were deferred.
