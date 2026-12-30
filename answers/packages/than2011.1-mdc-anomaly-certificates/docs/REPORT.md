# Source and scope of the anomaly criterion

[Than and Rosenberg, *Consistency Properties of Species Tree Inference by Minimizing Deep Coalescences*](https://rosenberglab.stanford.edu/papers/ThanRosenberg2011-JCB.pdf), Section 4, p. 14, calls for a general characterization of MDC anomaly zones beyond the analysis of four taxa and the existence result on larger trees. [Than and Nakhleh](https://doi.org/10.1371/journal.pcbi.1000501) give the underlying clade decomposition and optimization principle for extra lineages.

## Model

Use the multispecies coalescent on a rooted binary species tree, with a single sampled lineage per species. The gene and candidate trees are rooted, binary and labeled on the same taxa. Merger order determines probabilities. Scoring uses only the resulting gene topology. At an internal candidate clade $A$, the contribution is the number of maximal gene subtrees wholly in $A$, less one. This is the extra-lineage count in the source model.

In the source consistency criterion the true topology must uniquely minimize the expected score. Equal best scores on distinct topologies preclude unique recovery. Here a strict anomaly means a strictly smaller score exists, and an optimal tie means the true topology minimizes the score alongside a different topology. Their union gives failure of unique optimality. Exchanging children does not create a different topology.

## Form of the answer

For any labeled species tree the [paper](paper.pdf) specifies the branch-length regions by necessary and sufficient split tests. Its finite polynomial construction characterizes which competing trees are better and which are tied. It gives the geometry along a chosen edge and explicit inequalities on a balanced four-leaf clade with an outgroup. The general description depends recursively on the input topology. It does not enumerate connected components of every zone in advance.

The obstruction to a local test uses rooted nearest-neighbor interchanges on candidate topologies. A smaller nonlocal score can coexist with a strictly larger score at every such neighbor. The [extension](../EXTENSIONS.md) applies to every larger size by replacing the outgroup. This existence statement concerns the constructed species trees. The split criterion and sign description apply to arbitrary species trees.

The [formalization map](FORMALIZATION.md) distinguishes finite algebra and tree comparisons from the derivation of their probabilistic interpretation.
