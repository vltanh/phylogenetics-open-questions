# Counting bounded-level networks from generator sides

Gambette, Berry and Paul's rooted multigraphs allow parallel arcs and unlabelled sink hybrids. A fixed taxon set admits arbitrarily many networks at level one. The bivariate series gives exact finite counts when the total hybrid count is specified. Its orbit formula includes moving sides occupied by identical taxonless subgraphs. [Source question](https://doi.org/10.1007/978-3-642-02441-2_26) · [Manuscript](docs/paper.pdf)

For simple rooted networks with at least two outgoing bridges per nontrivial block, the orbit formula gives rational head series and Lagrange coefficients at every fixed level. It accounts for stabilizers of unoccupied arcs in Stufler's Eq. (3.1) and applies the two-exit cutoff. The corrected formula recovers the rooted counts of Bouvel, Gambette and Mansouri, gives a strict rank-three head numerator, and evaluates the level-three constants in Stufler's asymptotic. [Stufler](https://doi.org/10.1002/rsa.21065) · [Bouvel, Gambette and Mansouri](https://doi.org/10.1007/s00285-020-01543-5)

~~~sh
python algorithm/count.py original --level 3 --leaves 4 --rank 4
python algorithm/count.py reduced --level 3 --leaves 6
python algorithm/count.py reduced --level 3 --leaves 6 --rank 5
python -B checks/verify.py
python -B checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
~~~

Each output row starts with the ordinary taxon count. A hybrid budget selects counts by total hybrid number. With no budget, reduced mode sums the possible hybrid counts. The singleton is a labelled atom. Subtract its entry at one label and zero hybrids to enforce a root with two outgoing arcs.

The Lean scope covers degree counting, finite side-action and stabilizer results, the rank bound on reduced head trees and the rank-three polynomial identity over explicit signature data. The executable checks connect that table to the generators, expand labelled head graphs, compare marked Lagrange coefficients and evaluate the growth constants. [Claim map](CLAIM_MAP.md) · [Comparator](lean/palomar/GeneratorEnumeration/comparator.json) · [Credits](docs/CREDITS.md)
