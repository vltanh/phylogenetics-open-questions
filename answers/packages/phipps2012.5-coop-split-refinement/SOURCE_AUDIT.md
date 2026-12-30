# Source conventions

## The graph and the question

[Phipps and Bereg, *Optimizing Phylogenetic Networks for Circular Split Systems*](https://doi.org/10.1109/TCBB.2011.109) define a COOP network, split networks and realization in Section 1, p. 536. COOP specifies the unrooted leaf labelling and the ordered outer-face embedding. Realizing the weighted taxon metric is a separate predicate. The cut of each split must leave exactly two connected components, one for each taxon part. A component with no taxa violates this definition, even if all pairs of taxa can be classified correctly.

Section 5, p. 545 and Figure 21(c) describe the transformation by subdividing edges according to their contributing splits. Section 6, p. 546 asks whether the COOP output always admits a transformation into a split network. The [paper](docs/paper.pdf) permits every order of contributing labels on each edge and unrestricted slopes. It preserves the old vertices and uses separate replacement paths. No suppression of old vertices, addition of shortcuts, merging of subdivision points or rebuilding of the graph from the split system is part of this operation. The budget variant permits different labels on replacement pieces.

## Printed choices of Algorithm A2

| Source | Interpretation in the construction |
| --- | --- |
| Section 4.1, p. 542 and Figures 17 and 18 | Separate each singleton component at the corresponding dividing position. This leaves its leaf on a pendant. Compatible restrictions give a tree. |
| Section 4.2, p. 542 | A lone split gives an edge. In the connected calls with more splits, explicit nonincident pairs exclude the clique base case. |
| Section 4.3, p. 543 and Figures 19 and 20 | Perturb joint endpoints without crossing them. Within a gap use decreasing cyclic distance to the other gap. The mark immediately before endpoint `j` separates it from its predecessor. Minimum size is certified by disjoint demands from nonincident pairs. |
| Section 4.4, p. 543 | The sectors of the endpoints encode restriction to the marks. Discard a constant restriction. Add the prices of all labels with the same remaining split. Inscribe the recursive network. |
| Section 4.5, p. 545 | Inspect the inner boundary except tree branches. Take the union of all edge labels from the adjacent faces and test incidence in the original system. Merge faces after each deletion. Then test the outer polygon for redundant edges. |
| Section 5, p. 545 | Expand each old edge to one piece per contributing label. The failed cut is independent of geometric conventions, including Equal Angle slopes. |

The printed rule permits the chosen starts of the greedy scans. The counterexample disproves a guarantee covering all permitted runs. It makes no prediction about a particular Java release, other minimum partitions or an algorithm optimizing over the available choices.

## Stronger geodesic axiom

[Huson and Bryant, *Application of Phylogenetic Networks in Evolutionary Studies*](https://doi.org/10.1093/molbev/msj030) use the shortest-path condition (N2). [Bryant and Huson, *NeighborNet*](https://doi.org/10.3389/fbinf.2023.1178600) formulate an all-vertex condition (N3) in Section 5.1. The seven-position core separates that property from the printed cut and drawing requirements. The repeated-label obstruction is independent of whether paths are optimized for weights or for the number of edges. [Dress and Huson, *Constructing Splits Graphs*](https://doi.org/10.1109/TCBB.2004.27) address construction from splits, which can change the graph.

The twelve-leaf network has a failed cut and a metric defect. Its cut failure answers the unrestricted question. The seven-position core is a metric realization with successful cuts. Its geodesic failure leaves a distinct restricted question about drawing every metric-realizing A2 output.
