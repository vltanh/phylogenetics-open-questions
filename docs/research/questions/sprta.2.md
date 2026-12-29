# Tree-based network summaries of SPRTA placements

For a rooted binary maximum-likelihood backbone on $n$ taxa and $m$ retained legal SPRTA placements, a tree-based network with $n-1+m$ reticulations displays the backbone and every individual placement, including internal clades. It also displays simultaneous moves of disjoint clades with destinations outside their union. For direct links at fixed ports, maximum-weight acyclic retention is NP-hard and admits an exact algorithm parameterized by the largest strong component of the interaction graph.

The construction uses supplied branch support and a threshold. Each alternative has a designated switching. The network can display additional trees. Individual conditional scores do not define a joint distribution on those trees.

[Paper](../../../answers/packages/sprta.2-acyclic-augmentation/docs/paper.pdf) · [Proof map](../../../answers/packages/sprta.2-acyclic-augmentation/docs/FORMALIZATION.md)
