# huber2022.4 · Weighted phylogenetic cacti from inter-leaf path lengths

A positive weighted unrooted binary cactus is identifiable from the multiset of simple-path lengths for each pair of labelled leaves if every cycle has at least four ports. Any number of cycles is allowed. Both the topology and all edge lengths are recovered, including a long cycle edge that every shortest route avoids. On a sunlet with at least four leaves, the shortest and longest distances alone suffice. A family of positive three-leaf sunlets has two different circumferences and identical full data. These are sufficient conditions for the weighted reconstruction question in Section 6 of Huber et al. [Source paper](https://doi.org/10.1016/j.dam.2021.09.026)

[Read the six-page manuscript](paper.pdf) or [view its TeX source](paper.tex). The manuscript gives the general proof, a numerical triangle ambiguity, prior work, and a theorem correspondence table.

## Observations and reconstruction

Each route is vertex-simple. Its weight is the sum of the lengths of its edges. Every distinct route contributes one entry to the multiset, so two tied routes supply two entries. All results concern exact measurements. The mathematical lengths are real and the implementation takes exact rational input. Internal vertices of the original network have degree three. Labelled graph isomorphism may rotate or reflect a cycle and must preserve its edge lengths.

For a sunlet, subtracting its shortest length from its longest cancels the pendant contributions. Four ports determine the circumference from their six contrasts. Distances to two landmarks locate every port, and the sum of the endpoint measurements recovers the pendant lengths. With multiple cycles, the algorithm first recovers the tree of cycle branches from the numbers of routes. Subset-sum inversion recovers the individual arc contrasts along each route through the tree. Processing children before their parent assigns these contrasts to named ports. Removing the recovered shortest cycle arcs from the shortest distances leaves an additive metric for the bridges.

## Reproduce

The package pins Lean and Mathlib at 4.37.0-rc1. From this directory run

~~~sh
lake build
lake env lean Audit.lean
python verify.py
uv run --with networkx==3.7 python test_cactus.py
~~~

The cactus test uses NetworkX 3.7 for an independent labelled and weighted graph isomorphism check. If it is already installed, run `python test_cactus.py` directly. The exact reconstruction modules otherwise use the Python standard library. To regenerate the manuscript run the following command twice.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
~~~

[reconstruct.py](reconstruct.py) exposes `sunlet_realizations`, `unicyclic_realizations`, their unique-reconstruction wrappers, and `reconstruct_circle`. As a command it reads a JSON object with `taxa` and `pairs` keys and returns each feasible positive unicyclic realization. Each pair entry consists of its two taxon names and an array of one or two lengths. Integers and rational strings such as `"7/2"` are accepted. [cactus.py](cactus.py) exposes `reconstruct_cactus(labels, pairs)` for a full triangle-free binary cactus, including trees. The argument `pairs` maps unordered taxon pairs to arrays of positive path lengths. The returned object includes the labels, weighted edges and recovered cycles. [verify.py](verify.py) and [test_cactus.py](test_cactus.py) contain working inputs and comparisons with direct graph-path enumeration.

## Lean declarations and scope

| Source | Checked statement |
| --- | --- |
| [CycleRoutes.lean](CycleRoutes.lean) | `simple_walk_supports` and `card_simple_paths` classify Mathlib simple paths on an explicit finite sunlet for all orders at least three. `two_path_weights` computes the two actual edge sums for arbitrary signed weights. For nonnegative cycle weights, `observed_eq` gives the exact multiset including both copies in a tie. |
| [Circumference.lean](Circumference.lean) | `circumference_unique` and `unique_candidate` recover the circumference from the unordered triple records of four ports with positive successive gaps. |
| [Coordinates.lean](Coordinates.lean), [Triangles.lean](Triangles.lean) | `weighted_records` identifies the normalized coordinates and pendants from endpoint measurements given the four-port data and an oriented landmark. `three_port_ambiguity`, `two_triangle_families` and `stem_shift` prove the finite example and parameter family. |
| [AttachedTrees.lean](AttachedTrees.lean), [WeightedBranch.lean](WeightedBranch.lean) | `partition_by_counts` identifies attachment classes given the one-path criterion; `whole_unicycle` gives equality of augmented branch metrics. `Branches.augmented_tree_unique_offdiag` proves labelled, length-preserving isomorphism of valid planted binary trees from the arms and off-diagonal within-branch distances. |
| [PathFactors.lean](PathFactors.lean), [CactusTrace.lean](CactusTrace.lean) | `Factors.unique_factors` proves uniqueness of sorted nonnegative factors including zeros. `Factors.intersection_exterior`, `Factors.port_contrasts_not_constant` and `CactusTrace.agree` recover the contrast tables on a given child-before-parent layout from the appropriate factored rows, with the unused diagonal fixed. |

The arbitrary-cactus path decomposition, construction of the count-tree layout from a graph, additive tree recovery for its bridge tree, and final weighted graph assembly are proved in the manuscript. The executable checks reconstruct actual full graphs. The Lean results prove the stated components and the extraction of the contrast tables on a supplied layout. The paper's identification result concerns weighted cacti with the specified cycle lengths. The general weighted level-two problem remains open here.
