# Two-taxon reduction for the NELP conjecture

Any root-to-leaf collision in a funnel-free network persists on a suitable taxon pair under every reduction order. Indistinguishable networks admit integer reweighting preserving NELP status and bounded by $d^{d/2}$ for $d$ indexed lengths. For a funnel-free network on two taxa, simultaneous coordinate maxima characterize tree topology and determine the realization uniquely. The conjecture holds whenever either side has tree topology.

The general question is open. See the [question](../../../questions/pardi2015.1.json), [paper](docs/paper.pdf), [TeX](docs/paper.tex), [sources](docs/SOURCES.md) and [credits](docs/CREDITS.md).

For a two-taxon display, record the depth of the fork and the pendant length to each labelled leaf. Compute the maximum of each coordinate separately. Theorem 4 shows that a funnel-free realization is a tree exactly when the resulting triple occurs. In that case the coordinate projections recover the edge length sets. A zero branch depth means that the root itself branches.

## Verification

Lean models rooted weighted displays by compatible paths, root distances and shared prefix lengths. It proves pair detection for all suppression orders, survival at the collision length, the mixed pair reduction, the joint maximum criterion, rectangular rigidity, the tree case and integer reweighting. Section 1 interprets these coordinates as metric trees. The finite enumerators are separate.

The [proof map](docs/FORMAL_SCOPE.md) relates the statements to the manuscript. The [standalone archive](submission/palomar-source.tar.gz) includes the pinned Lean project, proofs, paper and executable checks. Run these commands from the package directory with Python 3.10 or later and the pinned Lean toolchain.

~~~sh
python3 -B checks/verify.py
python3 -B checks/package.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
~~~

The [Python checks](checks/verify.py) reconstruct trees from display coordinates, compare direct and restricted observations, test opposite suppression orders and recover edge sets at joint maxima.

The optional [C++17 search](checks/search.cpp) tests every nonempty subset of {1, 2} as the length set on each edge. The arguments limit vertices and arcs respectively. Its finite search finds no mixed pair within these limits.

~~~sh
c++ -O3 -std=c++17 checks/search.cpp -o search
./search 6 10
~~~
