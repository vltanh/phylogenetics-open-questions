# Source and scope

## The optimization problem

[Paul Phipps and Sergey Bereg, *Optimizing Phylogenetic Networks for Circular Split Systems*](https://doi.org/10.1109/TCBB.2011.109), IEEE/ACM Transactions on Computational Biology and Bioinformatics 9(2), 535–547 (2012), defines the model in section 1, especially p. 536. The circular taxon order is fixed. Labelled taxa are precisely the leaves on the exterior face. Only bounded faces count. Realization concerns shortest-path weights, so a COOP realization can use edges without a split coloring. A label shown at a polygon vertex represents a zero pendant in the nonnegative model.

Section 6 on p. 546 distinguishes the complexity of constructing a minimum-face network from recognizing optimality of a supplied network and from the performance of Algorithm A2. The subject here is construction. The question of NP-hardness is open. The bit model uses supplied rational split weights or a rational distance matrix and the explicit order. The fixed-order matrix test is the mixed-difference identity in the [paper](docs/paper.pdf). Duplicate chords are combined before taking the support.

## Distances and edges

[Yu Chen, Pavlo Pylyavskyy and Zihan Tan, *Paths and Intersections: Repelling Pairs*](https://arxiv.org/abs/2607.02883v2), sections 2 and 5, introduce a shortest-path obstruction for pairs that repel. Theorems 1 and 23 concern shortest path structures and chain capacities on a disk graph. Theorem 36 concerns minimum edge count with general boundary terminals. Its objective supplies an edge lower bound on its domain. The paper's corollary applies to any such bound.

For the face problem, a disjoint family of positive chords strictly separating gaps produces mutually repelling matches of terminal arcs. The reverse construction uses the numerical shelling and an exclusive-or extension of interval colors. It does not invoke a shortest-path structure theorem. In particular the argument applies to different leaves at distance zero. The simple witnesses for the edge bound, the interval-dual construction and the filling algorithm use different objectives and hypotheses.

## Isometric fillings

[Joseph Briggs and Chris Wells, *A discrete view of Gromov's filling area conjecture*](https://arxiv.org/abs/2602.17859), Question 1.3 and Theorem 2.1, give the discrete cycle problem and a lower bound for abstract triangulations. A triangulated disk is among the allowed triangulations. With unit distortion the leading lower bound on total vertices is \(n^2/8\).

[Sergei Ivanov, *Filling minimality of Finslerian 2-discs*](https://arxiv.org/abs/0910.2257), section 3, relates consecutive differentials of cyclic maps to an area estimate. [Marcos Cossarini, *Discrete surfaces with length and area and minimal fillings of the circle*](https://arxiv.org/abs/2009.02415), studies discrete area for wall systems. The disk argument here uses integer differences on ordinary undirected triangles. Changes of the flat edges control consecutive determinants. Intersections of shortest paths bound those changes, giving the leading lower bound \(n^2/6\) on disks. This use of the Jordan curve theorem restricts the topology.

[Runtai He, *An Upper Bound for Discrete Isometric Filling of Cycles*](https://arxiv.org/abs/2605.08909), Theorem 1, constructs concentric triangulated annuli capped by a cone. This is a disk, with total vertex count at most \((1/6+o(1))n^2\). When every gap diagonal occurs, each shorter gap arc admits a full matching to the opposite arc. Thus the boundary distances must equal cycle distances. Subtracting the rim vertices gives the corresponding extremal face bounds. The search algorithms use an elementary cylinder construction for their finite size limit.

## Formal and executable inputs

The [proof map](docs/FORMALIZATION.md) identifies the specialized numerical lemmas, the use of plane rotation systems and the geometric arguments in the manuscript. [Third-party notices](lean/THIRD_PARTY.md) record the origin and license of the map and orbit code. The small-support conflict test in [the executable checks](checks/test_fillings.py) is a comparison with the bipartiteness criterion for [phipps2012.2](../../../questions/phipps2012.2.json). Neither disk search uses that test.
