# When do rooted triplets have a unique network witness?

Question `to2009.5` recurs in `habib2012.4`. The three-exit version appears in `vaniersel2009.10`. The paper gives the answer with and without a level cap and an exact, executable uniqueness test for every fixed level in the three-exit class. It also characterizes full positive profiles at level one under the original degree convention.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Evidence and formal gaps](docs/REPORT.md) · [Sources](docs/CREDITS.md)

From `checks/`, `from bounded_level import count_reduced` provides the finite-level signed counter. Its input is a taxon iterable, a nonnegative level cap and iterables of required and forbidden triples `(a,b,c)`, meaning the cherry a,b with outgroup c. A count of one certifies uniqueness. For positive level-one data the faster `count.count(taxa, triplets, mode)` supports the modes `binary` (triangles permitted), `reduced` and `tree`. Both use standard Python. From the package root run `python3 checks/verify.py` to replay the small-graph comparisons.

The Lean source and standalone Palomar bundle are in `lean/`. Eight result proofs remain unfinished. Compilation is deferred.
