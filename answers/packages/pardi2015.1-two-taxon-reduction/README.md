# Indistinguishable weighted networks with different NELP status

[Question](../../../questions/pardi2015.1.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMAL_SCOPE.md) · [Sources](docs/SOURCES.md)

The NELP conjecture of Pardi and Scornavacca is false. A funnel-free network with unique weighted path lengths for each pair of endpoints and a funnel-free network with a collision display exactly the same rooted weighted trees. The counterexample uses two taxa, edge values in {1, 2} and just one multivalued edge. The general family permits arbitrary positive stem, increment, branch and terminal lengths.

In Figure 1 the paths through different parents can have the same total length in network N. The longer stem compensates for the shorter route to the leaf. The corresponding tree is present in T as well. The shared tree set records the root and every branch length, with no multiplicities. The example disproves uniqueness among all canonical forms. The published uniqueness theorem within the NELP class still applies. NELP status is invariant when either network has tree topology.

The [independent checker](checks/counterexample.py) compares compatible path families with a separate enumeration of weighted parent choices. It prints the common triples of stem length and pendant lengths for the small integer example.

~~~sh
python3 -B checks/counterexample.py
~~~

## Pair restriction and reweighting

Any root-to-leaf collision in a funnel-free network persists on a suitable taxon pair under every reduction order. Indistinguishable networks admit integer reweighting preserving NELP status and bounded by $d^{d/2}$ for $d$ indexed lengths. For a funnel-free network on two taxa, simultaneous coordinate maxima characterize tree topology and determine the realization uniquely.

## Verification

Lean proves the explicit graph construction, exhaustive path tables, display set formulas, mixed NELP status, the small integer instance, pair restriction, rectangular rigidity and common integer reweighting. Section 1 interprets the display coordinates as rooted weighted trees. The independent enumerators are separate.

The [standalone archive](submission/palomar-source.tar.gz) contains the pinned Lean project, proofs, paper and executable checks. From the package directory run the commands below with Python 3.10 or later and the pinned Lean toolchain.

~~~sh
python3 -B checks/verify.py
python3 -B checks/package.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
~~~

The [Python checks](checks/verify.py) reconstruct trees from display coordinates, compare direct and restricted observations, test opposite suppression orders and recover edge sets at joint maxima.

The optional [C++17 search](checks/search.cpp) tests every nonempty subset of {1, 2} as the length set on each edge. The arguments limit vertices and arcs respectively. The limits below stop short of the NELP network in Figure 1.

~~~sh
c++ -O3 -std=c++17 checks/search.cpp -o search
./search 6 10
~~~
