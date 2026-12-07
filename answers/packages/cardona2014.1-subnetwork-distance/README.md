# Computing the subnetwork distance with bounded hybrid indegree

The subnetwork distance \(\sigma\) compares the multisets of complete descendant graphs of two rooted directed acyclic graphs. It counts each rooted occurrence and retains sharing, arc directions, and taxon labels. For a fixed threshold \(t\), the distance is computable in polynomial time when every nonsink has a child of indegree at most \(t\). This includes tree-sibling time-consistent networks of fixed hybrid indegree and arbitrary tree outdegree. [Manuscript](docs/paper.pdf) · [Original question](https://doi.org/10.1155/2014/254279)

Every descendant graph inherits the child condition. Refinement propagates uniquely colored sinks backwards through children whose sets of parents fit in a splittable color class. The resulting colored isomorphism queries use Neuen's algorithm. The metric itself is due to Cardona and colleagues. [Original metric](https://doi.org/10.1109/TCBB.2009.33) · [Isomorphism algorithm](https://doi.org/10.4230/LIPIcs.ICALP.2020.88)

At threshold one, `checks/distance.py` computes the exact distance using keys formed by a taxon and a path length. Supply each graph as a mapping from vertices to their children and supply a distinct label for every sink. Run `python checks/verify.py` for comparisons with independent permutation codes and for examples with large hybrid degrees.

Lean verifies the finite refinement bound, closure of the child condition in descendant graphs, reduction from the indegree bound, and exact existence, injectivity and adjacency recovery for threshold-one keys. The general runtime uses the published graph isomorphism subroutine. [Lean proofs](lean/SubnetworkDistance/Main.lean) · [Source archive](palomar-source.zip)
