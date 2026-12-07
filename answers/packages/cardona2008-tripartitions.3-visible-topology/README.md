# The topology determined by unweighted arc tripartitions

For rooted leaf-labelled DAGs on the same taxa, equality of unweighted arc tripartition sets is equivalent to isomorphism of a labelled quotient. Visible vertices with the same reachable and mandatory leaf sets form one class. Each class retains its reachable and dominated classes and its leaf markings. Invisible vertices contribute ideals in the visible reachability order. A flag records whether a nonroot vertex has the root's profile. Arc multisets also retain the total indegree of each visible class or invisible ideal.

The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) proves the equivalence in both directions. Its examples show equal arc tripartition multisets for binary tree-child networks with different shortcuts and for DAGs with different reachability among invisible vertices. The scope follows the unweighted arc-head convention of [cardona2008-tripartitions.3](../../../questions/cardona2008-tripartitions.3.json). [Original article, Sections 3 and 10](https://doi.org/10.1016/j.mbs.2007.11.003)

The [exhaustive check](checks/verify.py) calculates reachability and domination from arcs and recovers multiplicities on rooted topologically ordered DAGs through six vertices. The [independent check](checks/independent.py) enumerates directed paths and checks the effect of repeated root profiles on arc sets and multisets.

## Lean and Palomar

Lean proves the visible order formulas, the convex chain property, and both quotient reconstruction equivalences. The [formalization report](docs/FORMALIZATION.md) gives the theorem correspondence and replay commands.

The [standalone source archive](palomar-source.tar.gz) and [checksum](SHA256SUMS) include a pinned Lake project, [Challenge](lean/palomar/TripartitionTopology/Challenge.lean), [Solution](lean/palomar/TripartitionTopology/Solution.lean), [Comparator](lean/palomar/TripartitionTopology/comparator.json), and [metadata](lean/palomar/TripartitionTopology/formalization.yaml).

Gabriel Cardona, Francesc Rosselló and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work.
