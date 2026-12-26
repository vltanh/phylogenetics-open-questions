# Proof correspondence

The [TeX source](paper.tex) and [proof references](paper_routes.tsv) use the numbering of the [paper](paper.pdf). [The definitions](../lean/LongEdgeParsimony/Defs.lean) fix a finite simple tree with degrees one and three and at least three leaves. Functions on the vertex type supply observations, and `Fits` consults them only at leaves. Scores sum distances on a representative pair of each unordered edge. A minimum ranges over all labelings fitting the observed orders, with no restrictions on internal orders beyond validity of the signed word.

## Circular orders and Lemma 1

A word on $M$ markers has length $M$ with all unsigned markers distinct. The sign bit is true for a positive marker. Its incoming extremity uses the sign bit and its outgoing extremity the opposite bit. [Walk](../lean/LongEdgeParsimony/Walk.lean) proves `inversion_reachable` for any pair of representatives by fixing a prefix. A shortest walk therefore exists. Each inversion may rotate or reverse and sign-flip the whole circle before and after a prefix reversal with sign changes. A walk of length zero connects representatives of the same circle.

[Circle](../lean/LongEdgeParsimony/Circle.lean) separates internal joints from closure and proves invariance under those free changes of representative. [Matching](../lean/LongEdgeParsimony/Matching.lean) proves `adjacent_matching` by extremity coverage and counting. [Distance](../lean/LongEdgeParsimony/Distance.lean) proves `breakpoint_eq` and `breakpoint_le_inversion` by bounding the change of joints in each move.

[Core](../lean/LongEdgeParsimony/Core.lean) proves injectivity of the selected features, their exact incidence in words with a guarded prefix and the singleton-flip construction. [Boundary](../lean/LongEdgeParsimony/Boundary.lean) sums incidence changes and relates them to the breakpoint objective. [Minimum](../lean/LongEdgeParsimony/Minimum.lean) gives attainment, optimal independent binary extensions and the equality condition on each feature. [Guarded](../lean/LongEdgeParsimony/Guarded.lean) gives `guarded_scores` for the core alone and `guarded_distances` for any fixed valid common suffix. Both assume valid words for all bit patterns.

## Lemma 2 and Theorem 3

[Forest](../lean/LongEdgeParsimony/Forest.lean) proves `boundary_identity` and `vertex_count` by counting degrees and induced forest edges. [Endpoint](../lean/LongEdgeParsimony/Endpoint.lean) proves `private_endpoint_bound` for an arbitrary extremity set $E$ if every incident joint occurs in at most one leaf. This includes joints joining a pad endpoint to a core marker at an ancestral node.

[PadMarkers](../lean/LongEdgeParsimony/PadMarkers.lean) extracts a permutation of the residues and distinctness of markers and sentinels from valid words. [PadEdges](../lean/LongEdgeParsimony/PadEdges.lean) decodes each internal joint, including the first and last, and [PadPrivate](../lean/LongEdgeParsimony/PadPrivate.lean) proves privacy and disjointness from core features. [PadDistance](../lean/LongEdgeParsimony/PadDistance.lean) proves `pad_distances` for any valid steps less than the odd modulus. The distance is twice Hamming distance plus $q+1$ if the steps differ.

[Color](../lean/LongEdgeParsimony/Color.lean) assigns a common leaf pad at internal vertices and charges the extra cost to the other leaves. [Padded](../lean/LongEdgeParsimony/Padded.lean) proves `odd_padded_scores` using leaf steps below $q$ that are distinct and words valid at every vertex for each core pattern. Interior input steps can all repeat any leaf step. Validity rules out nonunit steps when $q>1$. The specialization `padded_scores` takes an odd prime and positive leaf steps. The paper supplies the polynomial input construction and hardness reduction in Corollary 4.

## Theorem 5

[Forced](../lean/LongEdgeParsimony/Forced.lean) proves `unique_extension` by bounding the boundary of the disagreement set. The statement `saturated_split` uses a common displayed edge for the chosen columns, a guarded prefix at each leaf and the minimum change count on all selected core features. It gives both distance bounds even with varying suffixes. For `forced_edges`, guarded optimality supplies the minimum counts. The uniqueness condition in that specialization follows directly from `unique_extension`. The paper gives the graft construction, restriction argument, edge count and asymptotic distance promises.

## Theorem 6

[Prune](../lean/LongEdgeParsimony/Prune.lean) proves `eligible_minima` on any fixed binary tree by choosing minimum cuts of smallest size away from a common root leaf. [Path](../lean/LongEdgeParsimony/Path.lean) proves `eligible_path` for split profiles distinct up to complementation. The witness consists of eligible unit-coordinate moves whose total weight is at most weighted Hamming distance. [Weighted](../lean/LongEdgeParsimony/Weighted.lean) proves `weighted_pruning` by taking the union of such witnesses over tree edges. The Steiner minimum on the eligible cube is at most the weighted binary parsimony score on each topology.

For [component_sum](../lean/LongEdgeParsimony/Component.lean), the coordinates are nonconstant, distinct up to complementation and weighted by positive natural numbers. `ComponentPartition` requires that a set $K$ belongs to the family **if and only if** it consists of exactly the coordinates reachable from some coordinate by incompatibility steps. A zero-length path includes the starting coordinate. This accounts for isolated vertices and excludes extraneous subsets. For example, with all four rows of the binary square and unit weights, the only component costs three. Including a singleton as well would incorrectly give four.

[ComponentPath](../lean/LongEdgeParsimony/ComponentPath.lean) gives existence of witnesses and attainment. [ComponentMap](../lean/LongEdgeParsimony/ComponentMap.lean) proves the projection bound. [ComponentLift](../lean/LongEdgeParsimony/ComponentLift.lean) combines compatible lifts at a shared gate. [ComponentBlock](../lean/LongEdgeParsimony/ComponentBlock.lean) proves the oriented-side comparisons for the component minimizing its largest side. The component induction uses natural weights and does not require strict positivity.

The paper proves the reverse all-topology bound by turning a terminal Steiner witness into a binary tree. The restoration of repeated and complementary columns, reconstruction, enumeration and time analysis are manuscript arguments.

## Verification

[Challenge](../lean/palomar/LongEdgeParsimony/Challenge.lean) imports definitions. [Solution](../lean/palomar/LongEdgeParsimony/Solution.lean) imports the [proof library](../lean/LongEdgeParsimony/Main.lean). The [audit](../lean/scripts/Audit.lean) applies `collectAxioms` to every declaration in the library and Solution and checks the presence of every [Comparator target](../lean/palomar/LongEdgeParsimony/comparator.json). It permits only `propext`, `Classical.choice` and `Quot.sound`. Local Comparator replay passed with Lean, NanoDa and verified Con-Ron.

[Finite checks](../checks/verify.py) enumerate small circular orders and unrestricted ancestral labelings, check composite and prime padding, verify forced grafts, test cut and extension properties and compare direct all-topology scores with eligible and componentwise Steiner minima.
