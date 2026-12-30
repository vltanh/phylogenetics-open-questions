# Source review

## Sampling space

[Van Iersel, Janssen, Jones, Murakami and Reichling](https://arxiv.org/abs/2608.12430) use a single stem root, directed acyclic graphs and distinct leaf labels in Definitions 7 and 9. Definition 8 distinguishes fully labelled networks. Definition 14 fixes the numbers of leaves and reticulations. The conjecture at the end of Section 4.1, page 22, concerns increasing reticulation count and fixed leaf count. Section 4.2 gives the two-leaf, two-reticulation example with exactly one symmetric topology out of eighteen. The uniform law in the manuscript gives each leaf-labelled isomorphism class equal mass. The claim concerns topologies alone, without branch lengths or continuous parameters.

Internal labellings weight a topology in proportion to the reciprocal of the order of its leaf-fixing automorphism group, because that group acts freely on the distinct internal labels. The model separates this weight from the simple topology count. The probability of interest is the ratio of symmetric simple classes to all simple classes. In the auxiliary model with parallel arcs the automorphisms act on vertices and preserve arc multiplicities.

Definitions 12 and 13 give the vertical insertion and deletion. The height test in the proof selects enough valid insertions for a lower bound on weighted growth. The deletion used to obtain an upper bound on rigid counts allows parallel arcs in the smaller network. That step need not be a move within the simple space.

## Related enumeration

[Batle](https://arxiv.org/abs/2610.03856), Equation (2), gives the reciprocal weight. Definition 3.6, Proposition 3.7 and Theorem 3.8 describe the crossed cherry, the rank-three configuration and the low-rank counts. The crossed cherry supplies the expansion used here. The argument with conjugation of a transposition proves recovery from a rigid base at arbitrary rank.

Lemmas 6.11 and 6.12 of the same paper study the components of involutions and reductions to smaller networks. Theorem 6.13 gives leading coefficient `1/4` in the symmetry probability on the scale `r(r-1)/n^3` for fixed rank at least two, uniformly through `r ≤ n^(1/100)`. The relative error there is `O(n^(-1/2) + r^6/n)`. This range leaves out ranks much larger than the number of leaves. The uniform proof here uses the folded orbit graph to encode a connected region with a bounded alphabet, then controls the parallel-arc count by marking and contracting doubles. The resulting constants give order of magnitude across the full range. They do not identify an asymptotic leading coefficient at fixed leaf count.

[Yu and Zhang](https://arxiv.org/abs/2609.21772), Theorem 3.11 and Table 1, provide independent simple topology totals. The [simple census check](checks/verify.py) compares the totals at one to three leaves through rank four and reciprocal weights at ranks two and three against Batle's Tables 1 and 2. The [multigraph checks](checks/multigraph.py) test the projection and local recovery maps in the larger model.
