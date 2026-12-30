# Extending the rooted bipartition distance to phylogenetic networks

For rooted leaf-labelled DAGs with a common taxon set, let $p$ be the symmetric-difference size of the arc bipartition sets in the original paper. Then $D(N,M)=\max(p(N,M),\mathbf1_{N\not\cong M})$ is a metric on isomorphism classes and the pointwise least integer-valued metric majorizing $p$. It preserves every positive value of $p$, including the rooted Robinson–Foulds metric on reduced rooted phylogenetic trees and the source metric on tree-child networks with incomparable hybrid parents. This answers [cardona2008-tripartitions.4](../../../questions/cardona2008-tripartitions.4.json) for all tree-sibling networks and for the larger rooted DAG space. [Cardona et al., Sections 3, 9 and 10](https://doi.org/10.1016/j.mbs.2007.11.003)

The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) characterizes every extension that preserves the positive values of $p$. Distances inside one equal-bipartition class may be at most twice its distance to every other realized class. A variant uses capped distances between arc-cluster multiplicities to give additional resolution inside these classes.

For equal arc-bipartition sets, a label-preserving isomorphism fixes the matching of visible vertices in each common profile by topological order. This leaves at most $i!$ permutations of the $i$ invisible vertices, for $O(s^2+s\,i!)$ time on two input graphs of total size $s$. Exact general evaluation is polynomial-time equivalent to Graph Isomorphism, already for unrestricted tree-sibling time-consistent networks on three taxa. [GI-completeness, Corollary 5](https://doi.org/10.1155/2014/254279)

The [Python implementation](implementation/distance.py) accepts an arc list and a mapping from sink vertices to taxon labels. With its directory on the import path:

    from distance import RootedDAG, distance

    left = RootedDAG.from_arcs([("r", "a"), ("r", "b")], {"a": 1, "b": 2})
    right = RootedDAG.from_arcs(
        [("r", "u"), ("u", "a"), ("r", "b")], {"a": 1, "b": 2}
    )
    assert distance(left, right) == 1

The optional use_multiplicities argument selects the capped variant. The [exhaustive check](checks/verify.py) compares both lifts with brute-force labelled isomorphism for matched-label rooted DAGs through five vertices. The [independent check](checks/independent.py) uses canonical adjacency data under exhaustive internal relabelling, along with synthetic subdivision and balanced-tree examples.

## Lean and Palomar

Lean proves the minimum integer metric extension, the capped multiplicity extension, the exact fibre criterion, and the forced alignment statement for valid topological orders. The [formalization report](docs/FORMALIZATION.md) gives the theorem correspondence, replay commands, and scope.

The [standalone source archive](palomar-source.tar.gz) and [checksum](SHA256SUMS) include a pinned Lake project, [Challenge](lean/palomar/BipartitionLift/Challenge.lean), [Solution](lean/palomar/BipartitionLift/Solution.lean), [Comparator](lean/palomar/BipartitionLift/comparator.json), and [metadata](lean/palomar/BipartitionLift/formalization.yaml).

Gabriel Cardona, Francesc Rosselló and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work.
