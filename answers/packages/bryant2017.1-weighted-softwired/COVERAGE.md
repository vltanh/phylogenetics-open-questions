# Mathematical scope

[The declaration map](docs/theorem-map.tsv) relates the paper statements to proof names and Comparator exports. [The proof references](docs/paper_routes.tsv) record dependencies among numbered results.

## Embedded trees

[TreeDefs](lean/WeightedSoftwired/TreeDefs.lean) encodes each displayed edge by a finite set of arc identifiers. The transition law depends only on the product of the fidelities, so traversal order does not enter the likelihood. Embeddedness requires nonempty pairwise disjoint sets within a display. Alternative embeddings may reuse the same arcs. The general interpretation of an actual network subdivision as a tree with those sets is in the paper. The project takes the supplied display families as input.

[Synthesis](lean/WeightedSoftwired/Synthesis.lean) relates the symmetric transition matrix to the conditional recursion. [Cover](lean/WeightedSoftwired/Cover.lean) and [Extreme](lean/WeightedSoftwired/Extreme.lean) bound all rate assignments by conditional certificates with parsimony budgets. [Attainment](lean/WeightedSoftwired/Attainment.lean) combines subassignments and chooses copy or reset on each path to attain the optimum. [Routes](lean/WeightedSoftwired/Routes.lean) proves score invariance after forgetting the arc sets and gives the concrete routes for the quartet.

## Selection and fitting

[Profile](lean/WeightedSoftwired/Profile.lean) treats independent site choices, positive support, zero weights, general transfer and unrestricted separate probability vectors. [Network](lean/WeightedSoftwired/Network.lean) proves the weighted profile and joint optimum from the represented embeddings and the conditional probability recursion. [Scaling](lean/WeightedSoftwired/Scaling.lean) treats universal score comparisons, including repeated weights. [Aggregation](lean/WeightedSoftwired/Aggregation.lean) gives the sharp multiplicity factor for finite maps.

[Defs](lean/WeightedSoftwired/Defs.lean) numbers the network vertices by $o,u,v,w,h,1,2,3,4$ starting at zero. [Example](lean/WeightedSoftwired/Example.lean) verifies degrees, both switchings, suppression and leaf maps, nonisomorphism, binary extension minima and repeated reversals. [Reversal](lean/WeightedSoftwired/Reversal.lean) proves invariance under injective recoding and the exact threshold. The rooted trees are distinct even without requiring the leaf isomorphism to preserve individual names.

[Shared](lean/WeightedSoftwired/Shared.lean) proves normalization and uniqueness of the empirical fit for a fixed selection, the joint minimization criterion, the count update and the comparison for equal count vectors. Its finite site set must be nonempty for uniqueness, and optimization concerns the weights on the specified display set. The count search, its complexity analysis and the interpretation of the figure as an exhaustive display list are manuscript arguments supported by the independent calculations in [the checks](docs/AUDIT.md).
