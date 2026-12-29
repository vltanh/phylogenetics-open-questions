# Sources and interpretation

## Optimal configuration

[Pevzner, SIAM Journal on Applied Mathematics 52 (1992), 1763–1779](https://doi.org/10.1137/0152101) describes grid-path alignments and their costs in Sections 2 and 3. Section 4 defines configurations and gluing, and Section 5 counts the unordered pairs whose chosen shortest path uses each edge. Section 6, equations (7) to (9), first minimizes the weighted score over alignments of a fixed guide, then over the copies of the guide on the row labels. Section 7 asks about polynomial optimal star search on p. 1773, immediately before the conjecture.

Each clique shares just its center with the others. Every shortest path is unique. An edge joining leaves appears on its own pair's path alone. An edge joining a leaf to the center carries its own pair and the pairs from that leaf to each leaf outside its block. This gives the center-edge weight `k−ℓ+1`. The doubled score uses ordered pairs inside a block, avoiding halves.

[CS 238 lecture notes](https://www.cs.ucr.edu/`jiang/cs215/compbiol-dragonstar.pdf), Lecture 6, slide 83, state intractability for `ℓ > 3` by reference to three-dimensional matching. The notes identify Tao Jiang as instructor and credit Guohui Lin and Tao Jiang for typesetting. The restricted reductions here specify actual words, distances and exact costs for the weighted objective. [Bafna, Lawler and Pevzner (1997)](https://doi.org/10.1016/S0304-3975(97)00023-6) obtain the ordinary sum-of-pairs guarantee `2−ℓ/k` using balanced families.

## External complexity results

[Restricted exact cover](https://doi.org/10.1016/0304-3975(85)90224-5) is stated in Gonzalez, Appendix A, Theorem A.1. [Moore and Robson](https://doi.org/10.1007/s00454-001-0047-6) give hardness of cubic planar monotone one-in-three satisfiability. Taking clauses as elements and variables as triple indices directly supplies the regular incidence relation. A set of true variables witnesses exactly the selected triple condition. The construction does not need planarity.

[Kirkpatrick and Hell](https://doi.org/10.1137/0212040) give the graph factor hardness result used for the supplied-metric family. A clique factor is a partition into cliques of order `r`. Its permuted position representation fixes the block sizes and ensures coverage and disjointness. The line-graph construction in the paper supplies a second hard source for this reduction.

The [formalization map](docs/FORMALIZATION.md) identifies the Lean statements and their hypotheses. The classical hardness premises enter only the paper's complexity arguments.
