# Problem and prior work

[Part I](https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf), §§6.2 and 6.3, defines the uniform and root-suppressed Yule–Harding topology laws and asks about the performance of neighbor joining and the Agarwala tree fit. [Part II](https://doi.org/10.1016/S0304-3975(99)00028-6), Eq. (37) and Theorem 13, gives sufficient lengths and diameter estimates. The [full-matrix analysis](../../erdos1999-part1.2-random-tree-sequence-length/docs/paper.pdf) uses failure on an undefined logarithm. Clipping changes the input and requires a separate analysis of the first join.

[Bienvenu and Steel](https://doi.org/10.1007/s11538-024-01316-x) explain the conditioned Galton–Watson representation and fixed pattern occurrences. Section 3 of the manuscript uses a preorder suffix bound for growing radii and a breadth-first queue bound for widths. Searching sibling subtrees along a path gives a witness close to every leaf.

[Saitou and Nei](https://doi.org/10.1093/oxfordjournals.molbev.a040454) describe neighbor joining. The score here divides the usual criterion by the positive factor $n-2$. [Lacey and Chang](https://doi.org/10.1016/j.mbs.2005.11.003) analyze corrected distances under a four-state model on a caterpillar. The present trees have bounded topology-dependent lengths and a two-state channel.

[The arithmetic checks](../checks/verify.py) cover the moment induction, fringe words, gap ranks, reset representation, smoothing of count thresholds, order of exposure and strict score margin. The large-tree probability arguments are in the manuscript.
