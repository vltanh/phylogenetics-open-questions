# Exact likelihood maximization on a fixed number of taxa

This is a partial answer to [linder2005.8](../../../questions/linder2005.8.json). For a prescribed tree with a fixed number of leaves, independent fully observed sites, a uniform root and symmetric substitution, exact likelihood maximization takes deterministic polynomial bit time. The alphabet size and site-pattern counts may be given in binary. The [paper](docs/paper.pdf) treats free branch parameters, including the four-leaf Jukes–Cantor case in the source.

A threshold $a/b>0$ requires $a r^N\le b$, where $N$ is the total number of sites and $r$ the alphabet size. This gives an algorithm that can return a witness even when the supremum is unattained. To return the exact optimum in factored form, sample the stationary components on all faces of the closed parameter cube. Comparing these scores exactly distinguishes ties and decides attainment for finite or strictly positive finite lengths.

For an unbounded number of leaves the decision problem belongs to the existential theory of the reals. The exact complexity for that regime remains open here.

## Verification

~~~sh
python3 -B checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
~~~

The [proof map](docs/FORMALIZATION.md) identifies the [Lean statements](lean/FixedTaxonLikelihood/Main.lean) and the roles of the external sampling, logarithm and complexity results. The [source guide](docs/RESEARCH.md) gives primary references. See the [TeX](docs/paper.tex), [Comparator configuration](lean/palomar/FixedTaxonLikelihood/comparator.json) and [archive guide](SUBMISSION.md).

The [quartet code](src/quartet.py) supports exact rational tests of the formulas and compressed calculations. The global algorithms in the paper rely on real algebraic sampling beyond these tests.
