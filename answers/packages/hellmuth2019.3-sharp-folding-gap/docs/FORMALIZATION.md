# Formalization guide

[Manuscript](paper.pdf) · [Theorem map](theorem-map.tsv) · [Proof references](paper_routes.tsv) · [Reproduction](../VERIFICATION.md)

## Reading the objects

The question concerns the $N^*$ construction in [Hellmuth, Huber and Moulton](https://doi.org/10.1007/s00285-019-01414-8). The [author version](https://arxiv.org/abs/1812.09002) uses the same definition and figure numbers. The library namespace is `FoldingGap`. The [theorem map](theorem-map.tsv) gives the source module, library proof and Comparator target for each manuscript result.

| Source | Mathematical object | Lean representation |
| --- | --- | --- |
| Definition 1 | Planted network, with or without parallel arcs | [`Graph` and `Valid`](../lean/FoldingGap/Defs.lean), [`Multi`](../lean/FoldingGap/MultiDefs.lean) |
| Definition 2 | Vertex and arc placements, full $Q^2$ separation | [`Placement`, `Fits`, `Ordered`, `Reconciles`](../lean/FoldingGap/GeneDefs.lean) |
| Definitions 7 and 8 | Gene occurrences and event labels | [`Gene.Good` and `Gene.well`](../lean/FoldingGap/GeneDefs.lean) |
| Definitions 5, 9 and 10 | Raw multiplicity, pure regions and boundary sites | [`rawArity`, `mono`, `endParent`, `network`](../lean/FoldingGap/GeneDefs.lean), [boundary proof](../lean/FoldingGap/Cleanup.lean) |
| Section 5 | Display of an informative triple | [`Subdivision`](../lean/FoldingGap/BranchDefs.lean), [`Side`, `Shows`, `Covers`](../lean/FoldingGap/ClusterDefs.lean) |
| Section 10 and Figure 6 | Comparison networks for the example | [`Figure.input`](../lean/FoldingGap/FigDefs.lean), [display alternatives](../lean/FoldingGap/AltDefs.lean), [frontier rows](../lean/FoldingGap/ParetoDefs.lean) |

All quantified hosts in the optimization statements are finite. Increasing ranks certify acyclicity. The incoming and outgoing lists agree with multiplicity in `Multi` and have no repetitions in `Valid`. A directed walk cannot revisit a vertex. The top is the unique child of the plant.

The occurrence set consists of positions in the list `buds i` for each internal vertex $i$. This distinguishes equal labels even at one parent. Increasing ranks, unique internal parents below the root and the local species-set union in `Good` certify a reduced tree and its descendant species. The root has all species. At each speciation `well` requires unequal child sets for some pair. Repeated labels and overlapping sets are allowed.

The two endpoints of a placement coincide for a vertex. A duplication uses a network arc. Parallel arcs can share a representative in a placement because head and tail determine every comparison except equality of arcs, and choosing a common representative preserves required equalities. A fork needs distinct first child vertices. It can separate one child head from itself. [Local ancestry](../lean/FoldingGap/Event.lean) extends all parent comparisons to ancestors. The graph and event encodings interpret the source definitions. Identification of the biological labels in the source diagram is external to Lean.

## The fold and its inverse

The [raw graph](../lean/FoldingGap/GeneDefs.lean) gives inactive joint codes no incident arcs. Every repeated species receives one joint and one final arc, with incoming arcs counted by occurrences. The proofs [before, region and direct_or_boundary](../lean/FoldingGap/Cleanup.lean) compute the reached leaves, removed vertices and exterior parents for this graph. The direct adjacency rule retains mixed vertices and gives each species one attachment per distinct site. It uses the calculated boundary sets without a sequential vertex deletion routine.

[Network validity](../lean/FoldingGap/Network.lean), [placement](../lean/FoldingGap/Map.lean) and [degree bounds](../lean/FoldingGap/Bound.lean) yield [`direct_solution`](../lean/FoldingGap/Preimage.lean). [`Valid.openTree`](../lean/FoldingGap/OutputDefs.lean) expands the incident arcs of the terminal attachments. The inverse uses simple directed graph isomorphisms preserving the plant and each species. [`preimage_spectrum`](../lean/FoldingGap/Spectrum.lean) covers all larger gene counts by repeating an occurrence at its parent.

For display, a retained arc relation with unique parents, both branch points and all arcs on paths to the requested leaves encodes a subdivision of the rooted triple. [Pruning](../lean/FoldingGap/Branches.lean) and [extension to a switching](../lean/FoldingGap/Embedding.lean) prove the equivalence with the side test. The side bits can be chosen separately for each request. [`cluster_iff` and `shows_iff`](../lean/FoldingGap/Displays.lean) use the mixed subtree and the occurrence locations outside it.

## Extrema and the source example

[`Costs`](../lean/FoldingGap/OutputDefs.lean) uses the order $(h,r,t,v,e,\ell)$ in the paper. The block count takes the largest set of hybrids pairwise connected in the undirected graph after any third vertex is removed. A singleton counts. The excess sums $\max(0,\deg^-(v)-1)$, so the plant contributes zero.

[`Mode`](../lean/FoldingGap/MultiDefs.lean) records the independent conditions on comparison hosts. [`Necessary`](../lean/FoldingGap/GapDefs.lean) quantifies over all hosts in this mode. Its truth is the budget bit `Span.pos` for the input. [`optimum_exists`](../lean/FoldingGap/Existence.lean) derives attainment of monotone scores from the finite minimal cost set. [`exact_additive` and `exact_ratio`](../lean/FoldingGap/Sharp.lean) express greatest elements over optimal hosts. The latter assumes a positive score at the lower vector. [`Span.comb` and `Span.tiny`](../lean/FoldingGap/CombDefs.lean) supply simultaneous equality witnesses. [Spine detours](../lean/FoldingGap/Detour.lean) prove that all repeated species hybrids can lie together.

The binary-copy argument uses the recursive `Tree` datatype and `PairReconciles` in [Defs](../lean/FoldingGap/Defs.lean). The recursion is the speciation rule at every internal subtree vertex, with the common duplication placed on a real arc above the two roots. [`sharp_terminal_gap`](../lean/FoldingGap/Main.lean) gives the actual binary graphs, reconciliations and lower bound. [`folded_family`](../lean/FoldingGap/Copies.lean) checks terminality of the smaller host, disjointness, the child-list reading of the opened graph, refolding up to isomorphism and the lower bound with parallel arcs.

In [`Figure.input`](../lean/FoldingGap/FigDefs.lean) the species indices $0,\ldots,4$ denote $A,\ldots,E$. Internal indices $0,1,2,3$ denote the gene root and $X,Y,Z$. Index $4$ is the duplication on $D,D$, index $5$ the outer duplication on $E$ and its lower duplication, and index $6$ the pair $E,E$. Speciations are at $0,2,3$. Plant, event labels, multiplicities and these child relations fix the example. The networks `host`, `parallelHost`, `wide` and `thin` correspond to $P,Q,W,H$.

[Cut closure](../lean/FoldingGap/Region.lean), [boundary connectivity](../lean/FoldingGap/Boundary.lean) and the [level test](../lean/FoldingGap/Certificate.lean) constrain all host graphs displaying the specified conflicts. [Distinguishable positions](../lean/FoldingGap/Positions.lean) bound $t+\ell$. [`tiny_level`](../lean/FoldingGap/Narrow.lean) treats the exceptional case $t\le2$. The [frontier bounds](../lean/FoldingGap/Frontier.lean) and [exact table](../lean/FoldingGap/Pareto.lean) include both feasibility and exclusion of every other minimal vector. The score theorem compares the optimum over all admitted networks with the least score on the table.

## Scope

Lean proves the stated graph results and optimized costs for the encoded data. The choice of units, the reading of the published definitions and the diagram transcription are explained in the manuscript. The arguments use the cleaned construction on well-behaved inputs. They make no claim about arbitrary folding choices, computational complexity of optimization or temporal constraints on reconciliation.
