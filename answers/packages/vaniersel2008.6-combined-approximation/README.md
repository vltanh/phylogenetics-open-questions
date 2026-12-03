# Combining row and column bounds in pure parsimony haplotyping

The draft combines the number of candidate pairs per genotype with the column-based bound on the number of genotypes per optimal haplotype. It gives a deterministic PH approximation below 3.366 on the APX-hard (4,3) class. A separate grouping algorithm improves the column-only guarantee, including regimes with unbounded row ambiguity. [Original question](https://doi.org/10.1109/TCBB.2007.70232)

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rounding and grouping code](checks/solver.py) and [finite checks](checks/verify.py)
- [Prior work and source comparison](docs/SOURCES.md)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone Palomar source](submission/palomar-source.tar.gz)
- [Credits](docs/CREDITS.md)

The rounding code takes a rational certificate for the explicit pair LP. The paper uses an optimal certificate for the approximation ratio. The grouping code runs directly on a genotype matrix and can use fixed-size clique enumeration or the exact column-parameterized clique search.

~~~sh
python -B checks/verify.py
python -B checks/package.py --check
~~~

Seven Lean proofs remain unfinished. Compilation and Comparator were deferred.
