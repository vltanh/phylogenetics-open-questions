# Sources and scope

[Ebert and Hellmuth](https://arxiv.org/abs/2605.03827v3) ask in Section 7, p. 20, how the combinatorial structure of the comparisons constrains that of their realizations. Section 2 permits arbitrary degrees in phylogenetic networks subject to exclusion of outdegree one at indegree zero or one. Sections 4 and 5 provide network witnesses for feasible instances. The optimization here takes a unique root and a fixed label set. It permits shortcuts, reticulate leaves and branching vertices with multiple parents. Equality of optimum costs with the more general DAG problem is outside its scope.

Definition 3.2 requires LCAs at both endpoints of every required row. A reverse path in the required relation forces equality, and its absence forces strict order. Definitions 4.1 and 5.1 concern the following forbidden comparisons.

| Mode in this package | When a forbidden endpoint lacks a unique LCA | Excluded order when both are defined |
| --- | --- | --- |
| `strict` | Row satisfied | Strict descent |
| `weak` | Row satisfied | Descent including equality |
| `defined` | Row violated | Strict descent |

A supported pair is an unordered leaf pair appearing in some row. Repeated endpoints represent singletons. Since singleton LCAs are automatic, the support parameter only counts singletons that occur explicitly. Native layers impose reflexive required rows, comparisons between adjacent layers and singleton exclusions within a layer. In these rows the forbidden endpoints exist and are unequal, so the modes agree. The arbitrary-input lower bound uses the fact that a required irreversible comparison and a forbidden comparison in the same direction conflict in every mode.

[Jansson and Sung](https://doi.org/10.1016/j.tcs.2006.06.022) give the level convention. [Murakami et al.](https://doi.org/10.1007/s11538-019-00641-w) describe paths to leaves through vertices of indegree one in tree-child networks. These paths force distinct spare labels for nonfinal merges of the native layers. The small normal-network check uses the cherry and reticulated-cherry reductions of [Bordewich et al., Lemmas 3.1 and 3.2](https://www.math.canterbury.ac.nz/~c.semple/papers/BHMS18.pdf).

[Jukna and Sergeev, Section 2.1](https://web.vu.lt/mif/s.jukna/Knizka/linear.pdf) present Lupanov's decomposition by repeated Boolean subpatterns and the corresponding counting argument. In the LCA application, intermediate vertices can themselves be common ancestors. The block construction uses the least member of a predecessor set when possible and an incomparable pair of vertices otherwise. The latter choice prevents a new vertex from becoming a unique LCA. Retained child arcs ensure the old internal vertices respect the phylogenetic degree condition.

The arbitrary-input results concern excess. They give a finite minimization and sharp worst-case growth with support size. A sharp rate in terms of the number of rows alone and efficient recognition in restricted network classes remain separate questions.
