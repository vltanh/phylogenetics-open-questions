# Source review

## Question and conventions

Paul Phipps and Sergey Bereg, [Optimizing Phylogenetic Networks for Circular Split Systems](https://doi.org/10.1109/TCBB.2011.109), §1, use undirected networks with bijectively labelled leaves on the outer face in the given order. The metric is the sum of positive weighted circular split contributions. Realization means equality of shortest terminal distances. The face count excludes the exterior. Section 6, p. 546, asks about checking the optimality of a specified realization and raises a possible hardness barrier.

The data model in [the manuscript](docs/paper.pdf) allows nonnegative lengths, so a label on an exterior polygon vertex has a separate zero pendant. The explicit rank is edges minus vertices plus one. The positive-length model requires a positive singleton coefficient at every leaf for at least three taxa. Restoring these singleton lengths before contracting the remaining zero edges keeps each label a leaf. The comparison graph in the nine-taxon example uses zero pendants.

## Relationship to other results

- Phipps and Bereg, §2, Theorem 1, recognize the one-face case using incidence of the nonisolated splits. The event construction specializes to that test. The two-face sector argument uses a maximal incident clique on each side, accounting for shared boundary gap positions. Counting incompatible split pairs in a prescribed split network is a different optimization problem.
- H. Okamura and P. D. Seymour, [Multicommodity flows in planar graphs](https://doi.org/10.1016/S0095-8956(81)80012-3), supply the fractional flow theorem for planar networks with all demand ends on one face. The disk dual has this property. The cut-condition proof treats every coloring of the dual vertices by pairing the primal trail ends. Choosing a single path per demand uses simultaneous tightness. It does not require an integral multiflow theorem.
- Yu Chen, Pavlo Pylyavskyy and Zihan Tan, [Paths and Intersections, Repelling Pairs](https://arxiv.org/abs/2607.02883v2), §§1 and 2, give the repelling-pair relation and allow singleton terminal paths. The fan lower bound uses the elementary switching inequality. Their minimum-edge objective in §5 includes no fixed vertex count. The verification algorithm uses the dual routing argument independently of that preprint's realization algorithms.
- The [A2 excess example](https://github.com/vltanh/phylogenetics-open-questions/pull/1908) supplies the split weights, graph data, integer potentials and walk tables. [Reference.lean](lean/CoopVerify/Reference.lean) checks the tables against the real-length walk definition. [The comparison graph](checks/examples/three_faces.json) and [the A2 graph](checks/examples/four_faces.json) encode rotations and explicit terminal leaves. Optimality here concerns the supplied graphs, independently of how a heuristic chooses its output.
- The [minimum-face decision question](../../../questions/phipps2012.1.json) concerns optimization over all realizations. Its disk dual interpretation motivates the interval cuts. For verification the size of the given candidate already bounds the cap, which is enough for the nonoptimality certificate.

## Limits

The algorithm is fixed-parameter tractable in the bounded-face count. The exact polynomial event test covers rank at most two and decomposable cases described in the paper. General polynomial solvability and coNP-hardness are unsettled by these results. The [proof map](docs/FORMALIZATION.md) separates the verified finite mathematics from the planar and complexity arguments.
