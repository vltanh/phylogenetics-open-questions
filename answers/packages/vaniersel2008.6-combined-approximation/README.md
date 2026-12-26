# Combining row and column bounds in pure parsimony haplotyping

Rounding complementary pairs and repairing unresolved rows gives a deterministic approximation below 3.366 on the APX-hard (4,3) class. Grouping compatible genotypes gives a separate improvement over the source paper's nontrivial column-only guarantee, including regimes with unbounded row ambiguity. [Original question](https://doi.org/10.1109/TCBB.2007.70232)

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rounding and grouping code](checks/solver.py), [moment checks](checks/verify.py) and [literal-pair oracle](checks/oracle.py)
- [Sources](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone Palomar source](submission/palomar-source.tar.gz)

The rounding code takes a rational certificate for the explicit pair LP. The approximation ratio uses an optimal certificate. The grouping code runs directly on a genotype matrix and accepts either fixed-size clique enumeration or the column-parameterized clique search.

~~~sh
python -B checks/verify.py
python -B checks/oracle.py
python -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
~~~
