# Pure parsimony haplotyping approximation

The standalone archive contains the manuscript in `docs/`, exact synthetic checks in `checks/`, and the pinned Lean project. The library and Palomar Solution prove the results described in [the formal scope](docs/FORMAL_SCOPE.md). When using the source checkout, the scope is at [docs/FORMAL_SCOPE.md](../docs/FORMAL_SCOPE.md).

~~~sh
lake build
lake env lean scripts/Audit.lean
~~~
