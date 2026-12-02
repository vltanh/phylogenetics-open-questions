# Extending the rooted bipartition distance to phylogenetic networks

For rooted leaf-labelled DAGs with a common taxon set, let $p$ be the symmetric-difference size of the arc bipartition sets in the original paper. Then $D(N,M)=\max(p(N,M),\mathbf1_{N\not\cong M})$ is a metric and the pointwise least integer-valued metric majorizing $p$. It preserves every positive value of $p$, including the rooted Robinson–Foulds metric on phylogenetic trees and the source metric on tree-child networks with incomparable hybrid parents. This answers [cardona2008-tripartitions.4](../../../questions/cardona2008-tripartitions.4.json) for all tree-sibling networks and for the larger rooted DAG space. [Original Section 3 and Section 10](https://doi.org/10.1016/j.mbs.2007.11.003)

The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) characterizes every extension that preserves the positive values of $p$. Distances assigned inside one equal-bipartition class must be at most twice its distance to every other realized class. One such variant uses capped distances between arc-cluster multiplicities to give additional resolution inside those classes.

Values with unequal bipartition sets require only set comparison. For equal sets, a label-preserving isomorphism fixes the visible vertices within each common profile in topological order. This leaves at most $i!$ permutations of the $i$ invisible vertices, for $O(s^2+s\,i!)$ time on two input graphs of total size $s$. Exact general evaluation is polynomial-time equivalent to Graph Isomorphism, already for unrestricted tree-sibling time-consistent networks on three taxa. Semibinary tree-sibling time-consistent networks also have the published $\mu$-metric. [GI-completeness, Corollary 5](https://doi.org/10.1155/2014/254279), [Semibinary metric, Theorem 6](https://doi.org/10.1093/bioinformatics/btn231)

Pass the [standalone Python implementation](implementation/distance.py) an arc list and a mapping from sink vertices to taxon labels. With its directory on the import path, run:

    from distance import RootedDAG, distance

    left = RootedDAG.from_arcs([("r", "a"), ("r", "b")], {"a": 1, "b": 2})
    right = RootedDAG.from_arcs(
        [("r", "u"), ("u", "a"), ("r", "b")], {"a": 1, "b": 2}
    )
    assert distance(left, right) == 1

The optional use_multiplicities argument selects the capped variant. The [Python check](checks/verify.py) compares both values against brute-force labelled isomorphism for all matched-label pairs from rooted topologically ordered DAGs through five vertices. It also checks the triangle inequality and explicit collisions. [Check output](checks/results.json)

## Lean and Palomar

[Draft.lean](lean/BipartitionLift/Draft.lean) states the metric and minimality properties, the second lift, the exact fibre condition and the forced-alignment criterion. Four proofs are unfinished. Runtime and the reduction to Graph Isomorphism are argued in the manuscript.

The [standalone Palomar source archive](palomar-source.tar.gz) contains the [Challenge](lean/palomar/BipartitionLift/Challenge.lean), [Solution](lean/palomar/BipartitionLift/Solution.lean), [Comparator](lean/palomar/BipartitionLift/comparator.json), [metadata](lean/palomar/BipartitionLift/formalization.yaml), and the pinned Lake project. Lean compilation, kernel verification and Comparator execution are deferred.

Gabriel Cardona, Francesc Rosselló and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, implementation, executable checks and draft Lean source.
