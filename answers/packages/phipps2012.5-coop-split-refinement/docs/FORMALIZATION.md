# Formalization guide

The [paper](paper.pdf) uses the definitions in [Defs](../lean/CoopSplitRefinement/Defs.lean). The [Challenge](../lean/palomar/CoopSplitRefinement/Challenge.lean) states the targets with their definitions. [Solution](../lean/palomar/CoopSplitRefinement/Solution.lean) exports the same statements under `CoopSplitRefinement`, referring to checked proofs in `CoopSplitRefinement.Proof`.

## Graphs and distances

An `Edge m` has two natural-number endpoints and a finite set of split labels from `Fin m`. A graph lists the edges. Reference orientations index the pieces of an edge, while `LabelStep`, `PathWeight` and `WordPath` allow either direction. The minimum in `IsDistance` is attained. The edge cost is the sum of its split weights in the nonnegative reals. The vertex set before a label deletion includes every old vertex even when it becomes isolated. Reflexive reachability uses the empty walk.

For `ValidOrders`, each label of the original edge must occur exactly once, and the order must be nonempty. In `refined` the interior vertex at index `k` of edge `j` receives identifier `base + (m+1)*j + k`, starting at zero within each edge. [Chains](../lean/CoopSplitRefinement/Chains.lean) proves the index bounds, uniqueness, membership of pieces and the walk lift. These identifiers cover arbitrary disjoint new path interiors up to relabelling. [Subdivision](../lean/CoopSplitRefinement/Subdivision.lean) projects walks to old endpoints without increasing their cost. A marker weighting concentrated on a single split lets this argument test the cut after deleting that split.

[Optimal](../lean/CoopSplitRefinement/Optimal.lean) uses `advance` for a legal next step decreasing the disagreements. The predicate `sealed` tests that every tight step beginning in a specified set remains there. In [Plane](../lean/CoopSplitRefinement/Plane.lean), determinant signs imply the segment conditions in `hasPlaneDrawing`. The drawings have rational coordinates. With rational endpoints, any nonempty forbidden segment intersection contains a rational point, by solving the two line equations or considering an endpoint of a collinear overlap.

[Support](../lean/CoopSplitRefinement/Support.lean) uses the subgraph induced by vertices that reach a terminal after cutting a chosen label. Its edges may still carry the label. Every tight terminal walk survives in this subgraph, so vertex minimality forces access to a terminal for every old vertex. Single-edge tests suffice for minimality. The cut statement does not specify a drawing.

## Recursive construction

* The names `0` through `11` are the nonpendant attachments, `12,13` are the marks `p,q`, and `14,15` are `u,v`. The taxon leaves have identifiers `16+i`. Label numbers start at zero for `a`. Split `c` is `2`, and singleton splits start at `8`.
* `Cut.history` certifies a particular trace of the printed algorithm. `A2.Stage.connected` uses a common chord reachable from each chord by at most two incompatibility steps, a sufficient certificate for these calls. `separatePair` excludes an incident clique. The decreasing offsets in `row` give a noncrossing order for endpoints at a common gap.
* `Stage.legal` requires a selected slot in each oriented interval from a nonincident endpoint to another, excluding the start and including the end. A violation is exactly a pair of nonincident labels in one block. `Stage.minimum` quantifies over all admissible slot sets. `trace.valid` proves the bound by injecting the disjoint demands into any such set.
* `restriction` compares changes between consecutive mark profiles with the incident labels of the child gaps. For a nonconstant circular split these changes occur in precisely the two gaps of its restriction. No changes means a constant split. `wellFormed` requires distinct child chord pairs and disjoint label sets, implementing the merge of equal restrictions.
* `Cut.faces` uses the two inner arcs closed by the chord and the paired polygon arcs between consecutive marks. These are the bounded faces of the inscription in the [diagram](paper.pdf). `A2.prune` checks initial eligibility, eligibility in the stated deletion order with the adjacent faces joined after each step, and absence of eligible survivors. `necessary` quantifies over each tested polygon edge and supplies a terminal distance lost on removal.
* `Cut.isolates` checks the singleton splits, the endpoints and their pendant edges. `A2.coop` uses degree, connectivity and a straight-line plane drawing with all other vertices strictly to the left of a directed pair of consecutive leaves. This supporting-line certificate suffices for the required outer order.
* `A2.access` is necessary for the printed cut. Every vertex present before deletion must be able to reach some leaf after deletion. Theorem `counterexample` quantifies over all fresh bases at least 28 and all valid orders, and proves that even this necessary condition fails. `pieceBudget` allows an arbitrary nonempty set of labels per piece, subject to endpoint ownership and separate price bounds. It includes subdivisions preserving total cost under arbitrary relabelling.

## Metric-realizing core

The separate example uses terminal identifiers `0` through `6` and `7,8` for `p,q`. The split labels occupy `Fin 6`. In `witness_partition` a cut is indexed by the endpoint just before it. In `witness_call` the same marks are at slots just before endpoints `2,8,11`. The tight-step and sealed-set certificates yield the distance comparison for all positive weights. The repetition statement quantifies over every walk, irrespective of length. `witness_cut` characterizes which terminal pairs remain connected and requires each vertex to reach a terminal. Both parts are needed to conclude that precisely the prescribed components remain.

`Choices.localPoints` makes each selected subgraph's coordinates independent of all other choices. The direct equivalence with the Boolean clauses covers plane incidence and the prescribed displacements. A diagonal conflict with equal values represents a unary clause. Inconsistent values for the same index always give a tautology. The algorithmic interpretation, runtime, exterior-face test and attachment of further pendants to this core are separate explanatory consequences. The main counterexample includes its leaf attachment and ordered drawing in Lean.

## Proof map

Each row identifies the [TeX label](paper.tex), the exported name without its namespace, and the proof module. The [verification commands](../VERIFICATION.md) compare references inside the numbered proofs to their dependencies in Lean.

| TeX label | Target | Module | Content |
| --- | --- | --- | --- |
| `lem:bound` | `path_lower_bound` | [Paths](../lean/CoopSplitRefinement/Paths.lean) | The weighted symmetric difference bounds every walk. |
| `lem:distance` | `subdivision_distance` | [Subdivision](../lean/CoopSplitRefinement/Subdivision.lean) | Core distances survive subdivision, even with zero weights. |
| `lem:cut` | `subdivision_cut` | [Subdivision](../lean/CoopSplitRefinement/Subdivision.lean) | Deleting a label has the same effect on reachability among old vertices. |
| `lem:attach` | `subdivision_attach` | [Subdivision](../lean/CoopSplitRefinement/Subdivision.lean) | Each vertex still reaches an old vertex after deleting a label. |
| `lem:extend` | `extend_bits` | [Repetition](../lean/CoopSplitRefinement/Repetition.lean) | Toggling successive labels extends the side coordinates. |
| `thm:minimal` | `minimal_cuts` | [Support](../lean/CoopSplitRefinement/Support.lean) | Vertex-minimal realizations give the prescribed cuts for every order. |
| `cor:essential` | `essential_minimal` | [Support](../lean/CoopSplitRefinement/Support.lean) | Losing a distance under each edge deletion forces vertex minimality. |
| `lem:cascade` | `cascade` | [Calls](../lean/CoopSplitRefinement/Calls.lean) | The nested partitions and recursive labels follow the greedy minimum rule. |
| `lem:pruning` | `pruning` | [Failure](../lean/CoopSplitRefinement/Failure.lean) | The face test selects the indicated deletions in the interior. |
| `lem:perimeter` | `perimeter` | [Perimeter](../lean/CoopSplitRefinement/Perimeter.lean) | Each surviving polygon edge is needed by a terminal pair in its own call. |
| `lem:network` | `leaf_network` | [Geometry](../lean/CoopSplitRefinement/Geometry.lean) | The isolated singleton splits give a plane network with the leaves in circular order. |
| `lem:orphans` | `cut_failure` | [Failure](../lean/CoopSplitRefinement/Failure.lean) | The deleted split isolates the internal corners from every other old vertex. |
| `thm:negative` | `counterexample` | [Main](../lean/CoopSplitRefinement/Main.lean) | A permitted run has no subdivision meeting the split cut condition. |
| `thm:budget` | `arbitrary_labels` | [Arbitrary](../lean/CoopSplitRefinement/Arbitrary.lean) | The cheap edges force a failed cut under arbitrary relabelling within their budgets. |
| `lem:defect` | `metric_defect` | [Arbitrary](../lean/CoopSplitRefinement/Arbitrary.lean) | The first example misses a taxon distance for every positive weighting. |
| `lem:parts` | `witness_partition` | [Partition](../lean/CoopSplitRefinement/Partition.lean) | The greedy cuts in the seven-taxon example are admissible and minimum. |
| `lem:run` | `witness_call` | [Calls](../lean/CoopSplitRefinement/Calls.lean) | The restricted compatible system gives the path inside the polygon. |
| `thm:metric` | `witness_distances` | [Metrics](../lean/CoopSplitRefinement/Metrics.lean) | Original taxon distances are exact and the interior distance has a positive excess. |
| `lem:gap` | `witness_no_geodesic_subdivision` | [Metrics](../lean/CoopSplitRefinement/Metrics.lean) | The excess persists for every order of subdivision. |
| `thm:repeat` | `witness_repetition` | [Repetition](../lean/CoopSplitRefinement/Repetition.lean) | Every walk between the obstructing vertices repeats a split label. |
| `lem:goodcut` | `witness_cut` | [Drawing](../lean/CoopSplitRefinement/Drawing.lean) | The prescribed split cuts hold for all subdivision orders on the second example. |
| `thm:drawing` | `witness_cut_and_drawing` | [Drawing](../lean/CoopSplitRefinement/Drawing.lean) | The second example has a planar unit drawing with its split cuts. |
| `thm:boolean` | `boolean_drawing` | [Criterion](../lean/CoopSplitRefinement/Criterion.lean) | Pairwise conflicts characterize valid drawings for binary choices of paths. |
