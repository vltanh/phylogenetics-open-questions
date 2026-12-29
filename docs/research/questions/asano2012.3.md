# Path counts and strict descendants in phylogenetic network comparison

Paired leaf orders and moments of degrees zero through two separate path-count vectors exactly. On rooted networks with h vertices of indegree at least two in total, this computes multiset μ-distance in O(h+1) scalar sweeps. For unweighted tripartitions, packing ordinary and dominator descendants into words gives an exact comparison in O((M+E)(1+d/w)) time and linear space for M vertices, E arcs, d shared leaves and word width w.

Exact comparison uses the same distinct leaf labels in both networks. Tripartition scores require nonempty edge sets and allow matching against edge heads or all vertices. Random integer and small-prime sweeps also handle repeated and internal marks. Their outputs are lower bounds with finite failure guarantees under independent uniform sampling.

[Paper](../../../answers/packages/asano2012.3-integer-mu-fingerprints/docs/paper.pdf) · [Proof map](../../../answers/packages/asano2012.3-integer-mu-fingerprints/docs/FORMALIZATION.md)
