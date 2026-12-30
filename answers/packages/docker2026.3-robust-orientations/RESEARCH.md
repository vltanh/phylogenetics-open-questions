# Source question and boundaries

[Döcker and Linz](https://arxiv.org/pdf/2608.28654v1) define the prescribed-terminal orientation problem in Section 2. Their Theorem 4.6 gives NP-completeness on cubic graphs. Question 3 in Section 6, page 30, asks for fixed $q\ge2$ and permits arbitrary simple graphs. Reversal means a simultaneous change of $q$ distinct arcs. Acyclicity is the condition imposed on the result. Requiring the designated terminals to remain a source and a sink would prohibit reversal of their incident edges.

The cubic hardness result applies to the base instance. The reduction produces a uniform subdivision with vertices of degree two. An even path length gives a bipartite instance, including for odd $q$ by the positive-remainder test. The catalogue questions on regular degree, cubic graphs without four-cycles and network gadgets have different targets. There is no requirement that the subdivided graph be a binary phylogenetic network.

## Small examples

In the cube with binary vertex labels, direct each edge from the smaller Hamming weight to the larger one. The unique source and sink are `000` and `111`. Any directed path between adjacent vertices has length one, so each single reversal preserves acyclicity. In contrast, on the complete graph on four vertices every acyclic orientation is a linear order and has a transitive arc. These examples exercise the positive and negative cases of the reduction.

A directed triangle has no initial rank but admits a rank after deleting any one edge. On the length-two subdivision, reversing any one edge breaks the circuit, while reversing no edges leaves it intact. This illustrates why the general positive-remainder criterion quantifies over deletions.

## A different operation on trees

Subdividing an edge and resolving a polytomy have different effects on optimization. In the unit-cost indel problem of [Chindelevitch et al.](https://doi.org/10.1142/S0219720006002168), consider a single column with a letter in two leaves and a gap in two leaves. On a rooted star either possible root state needs at least two events. A binary refinement grouping like states into sister pairs permits a single deletion into the gap clade from a root with a letter. One event is optimal since the leaf states differ.

Thus a freely chosen internal state on a new branch can let leaves share events. Forbidding those events by assigning large branch costs changes the unit-cost objective. [Moutet, Rivals and Pardi](https://doi.org/10.1371/journal.pcbi.1012585) discuss the bounded-degree question in their introduction. The example explains an obstacle to that reduction and gives no complexity classification for binary indel parsimony.
