# Direct computation of hardwired Robinson–Foulds distance

[Asano et al., Section 7, p. 89](https://doi.org/10.1016/j.ins.2012.01.038) ask whether a faster method can compute the distance without first constructing the cluster collections. Section 1.1 counts one occurrence of the reachable leaf set of every vertex. In particular, repeated clusters matter, and each leaf contributes its singleton.

Cut the incoming arcs at every reticulation and group the original labelled sinks by their trees. On each side put missing labels in a separate group if necessary. A vertex can split only its own group. A sparse set of tests and a traversal of the forest identify which groups of the opposite partition it splits. If the split identifiers and representative bits of candidate rows agree, their only possible disagreement lies in the intersection of the split groups. The count and the sums of ranks and squared ranks in that intersection resolve the comparison exactly.

For combined vertex and arc counts $M,E$, total group count $g$ and address word length $w$, the [algorithm](../../../answers/packages/asano2012.1-direct-reticulation/docs/paper.pdf) takes deterministic $O((M+E)(1+g/w))$ time and linear space with word-sized labels. This includes linear time at bounded total reticulation, with no restriction on reticulation indegrees. The [spanning-tree proof](../../../answers/packages/asano2012.2-deterministic-runs/direct.md) gives a separate derivation for that case.

A strict improvement over the packed bound of Theorem 5 remains open for unrestricted networks. The Orthogonal Vectors reduction in the manuscript gives a conditional obstruction to a fixed polynomial saving in the exponent of input size. It allows logarithmic savings.

[Answer](../../../answers/answer--asano2012.1-direct-reticulation.json) · [Scope](../../../relationships/asano2012.1--answer--asano2012.1-direct-reticulation.json) · [Checks and Lean statements](../../../answers/packages/asano2012.1-direct-reticulation/README.md) · [Source formulation](../../../questions/asano2012.1.json)
