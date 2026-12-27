# Approximation bounds for the indel-parsimony linear relaxation

The Boolean clauses in the original formulation give a valid fractional relaxation. With \(L\) real columns and \(D\) gap-leaf entries in columns containing a present leaf, the manuscript gives a \(2H_D\) factor for symmetric opening costs, \((2+\sqrt L)H_D\) for symmetric affine costs, and \(L\) for asymmetric affine costs. A synthetic three-leaf star has an exact ratio of \(8/7\). [Catalogue question chindelevitch2006.2](../../../questions/chindelevitch2006.2.json)

The right-hand inequalities printed in the published Table 1 force equality across edges in each column. The relaxation used for reconstruction follows the left-hand Boolean rules and the affine objective in Section 3. [Chindelevitch, Li, Blais and Blanchette](https://doi.org/10.1142/S0219720006002168)

- [Manuscript](docs/paper.pdf) and [source references](docs/SOURCES.md)
- [Exact replay](checks/verify.py) and [independent rational certificate check](checks/oracle.py)
- [Lean scope](docs/FORMAL_SCOPE.md) and [standalone source](submission/palomar-submission.tar.gz)

The independent solver replay uses SciPy 1.18.1 and checks its output over exact rationals.

    python checks/verify.py
    python checks/oracle.py
    python checks/package_submission.py --check
