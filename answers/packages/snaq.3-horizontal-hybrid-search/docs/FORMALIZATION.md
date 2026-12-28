# Formalization of horizontal quartet search

The labels in [the paper](paper.tex) correspond to declarations in `HorizontalHybrid.Proof`. The [Challenge](../lean/palomar/HorizontalHybrid/Challenge.lean) and [Solution](../lean/palomar/HorizontalHybrid/Solution.lean) expose their short names under `HorizontalHybridChallenge`. The [target list](theorem-map.tsv) gives the qualified names. The [route table](paper_routes.tsv) records references in numbered proofs.

| Paper label | Lean declaration | Meaning |
| --- | --- | --- |
| `thm:root` | [`admissible_iff_screen`](../lean/HorizontalHybrid/Screen.lean) | A surviving edge admits an explicit rooted orientation and integer ages. Any such rooting survives the exclusions. |
| `thm:zero` | [`physical_hybrid_zero`](../lean/HorizontalHybrid/Physical.lean) | Every marked edge gets zero under the physical map. |
| `thm:range` | [`constrained_vectors`](../lean/HorizontalHybrid/Physical.lean) | Exactly the vectors vanishing on marked edges have a unique preimage. |
| `thm:dimension` | [`network_dimension`](../lean/HorizontalHybrid/Physical.lean) | The ordinary edge count plus twice the number of distinct marked children equals the input edge count. |
| `thm:count` | [`physical_grid_counts`](../lean/HorizontalHybrid/Physical.lean) | Independent finite assignments give the restricted and full physical cardinalities. |
| `thm:law` | [`scheduled_law`](../lean/HorizontalHybrid/Schedule.lean) | The first-coalescence and Bernoulli recursion yields probability rows, a positive floor and a perturbation bound. |
| `thm:loggrid` | [`log_grid`](../lean/HorizontalHybrid/Grid.lean) | Certified components attain minima on the continuous boxes and grids, with a logarithmic upper bound on their difference. |
| `thm:grid` | [`grid_error`](../lean/HorizontalHybrid/Grid.lean) | The linear bound follows from the logarithmic bound. |
| `thm:scheduled` | [`scheduled_grid`](../lean/HorizontalHybrid/Grid.lean) | Arbitrary schedules certify a finite topology list with an exponent involving only ordinary coordinates. |

## Rooting

[Defs](../lean/HorizontalHybrid/Defs.lean) indexes edges and vertices by finite ordinals. A directed mark stores its parent first. `IsSimpleBinaryCactus` is defined by simple vertex cycles, degree, connectivity and mark incidence. `ExcludedAt` uses an external walk avoiding all other vertices of the given cycle. `AdmissibleRoot` subdivides an edge, orients the induced arcs and checks reachability, acyclicity, binary degrees and ages.

[Circle](../lean/HorizontalHybrid/Circle.lean) and [Graph](../lean/HorizontalHybrid/Graph.lean) turn a simple return path into a cycle and control the incident cycle edges. [Retain](../lean/HorizontalHybrid/Retain.lean) and [Orient](../lean/HorizontalHybrid/Orient.lean) remove one mark per cycle and orient the remaining tree by cut sides. [Arcs](../lean/HorizontalHybrid/Arcs.lean) and [Degree](../lean/HorizontalHybrid/Degree.lean) count the list of actual rooted arcs. [Temporal](../lean/HorizontalHybrid/Temporal.lean) counts vertices reachable with marks traversable both ways, and [Rooted](../lean/HorizontalHybrid/Rooted.lean) uses age and hybrid status to rank the directed arcs strictly. [Outside](../lean/HorizontalHybrid/Outside.lean) and [Screen](../lean/HorizontalHybrid/Screen.lean) rule out a subdivided mark and an entrance through a forbidden bridge.

The age witness has natural values. With real ages the same necessity argument works by comparing ages at a cycle maximum, and the constructed integer witness embeds in the reals. The Euler interval screen, longest-path implementation of ages and operation costs are algorithmic arguments in the paper.

## Quartet scores

[Common](../lean/HorizontalHybrid/Common.lean) defines a schedule with an indexed family of split labels for each exposure segment. Each family has size at most six. A segment has an exponential survival factor and a uniform first pair, with the remaining mass supplied by the continuation. Each length coordinate can contribute two segments in fixed proportions, including the two root portions. `toss` averages over independent lineage bits. [Mix](../lean/HorizontalHybrid/Mix.lean) proves single-step estimates. [Schedule](../lean/HorizontalHybrid/Schedule.lean) combines them over a full schedule.

[Scores](../lean/HorizontalHybrid/Scores.lean) derives a logarithmic score modulus and its linear upper bound from `CFCertificate`. [Minimum](../lean/HorizontalHybrid/Minimum.lean) obtains minima by compactness and finite selection. [Grid](../lean/HorizontalHybrid/Grid.lean) uses coordinate rounding, first for arbitrary certified families and then for schedules whose certificates it constructs. The topology list must be finite and nonempty, and the observed rows must be probability vectors. Covering radii are hypotheses on the grids.

The graph theorem and schedule theorem are separate. The interpretation of a schedule as the quartet process on a given network, the root invariance result cited in the paper and the implementation of score evaluation in Julia are outside the formal statements. The [pinned tests](../checks/pinned_snaq.jl) compare the implementation against direct bit enumeration and fixed SNaQ scores. The exact minimization guarantee concerns a grid, while BOBYQA and topology moves are heuristic.
