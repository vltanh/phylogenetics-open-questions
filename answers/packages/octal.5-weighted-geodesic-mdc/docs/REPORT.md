# Statement and proof correspondence

Lean proves split retention, individual and simultaneous lineage bounds, the weighted optimum, the length formulas, the metric infimum and attainment under explicit coordinate and segment hypotheses, the matching approximation, the restriction bound and the finite quartet inequalities. The paper supplies the BHV geometry, the tree interpretation of placement costs, the batch implementation, running times and finite examples.

| Paper | Library | Declaration |
|---|---|---|
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `labels_join` |
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `labels_leaf` |
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `labels_nonempty` |
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `root_clade` |
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `label_subset` |
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `cluster_nonempty` |
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `singleton_clade` |
| Theorem 4 | [Basic](../lean/CompletionCosts/Basic.lean) | `laminar` |
| Theorem 4 | [Compose](../lean/CompletionCosts/Compose.lean) | `restrictSelf` |
| Theorem 4 | [Compose](../lean/CompletionCosts/Compose.lean) | `completionTrans` |
| Theorem 4 | [Graft](../lean/CompletionCosts/Graft.lean) | `graft` |
| Theorem 4 | [Choose](../lean/CompletionCosts/Choose.lean) | `upperClade` |
| Theorem 4 | [Choose](../lean/CompletionCosts/Choose.lean) | `insertionChoice` |
| Theorem 4 | [Lineage](../lean/CompletionCosts/Lineage.lean) | `lineageCover` |
| Theorem 4 | [Lineage](../lean/CompletionCosts/Lineage.lean) | `lineagePositive` |
| Theorem 4 | [Lineage](../lean/CompletionCosts/Lineage.lean) | `coverBound` |
| Theorem 4 | [Lineage](../lean/CompletionCosts/Lineage.lean) | `lineageOne` |
| Theorem 4 | [Lineage](../lean/CompletionCosts/Lineage.lean) | `lineageZero` |
| Theorem 4 | [Lineage](../lean/CompletionCosts/Lineage.lean) | `restrictionBound` |
| Theorem 4 | [Lineage](../lean/CompletionCosts/Lineage.lean) | `lineageLower` |
| Theorem 4 | [Count](../lean/CompletionCosts/Count.lean) | `lineageIdentity` |
| Theorem 4 | [Count](../lean/CompletionCosts/Count.lean) | `splitSidesCard` |
| Theorem 4 | [Step](../lean/CompletionCosts/Step.lean) | `insertOptimal` |
| Theorem 4 | [Optimum](../lean/CompletionCosts/Optimum.lean) | `lineageAttains` |
| Theorem 4 | [Optimum](../lean/CompletionCosts/Optimum.lean) | `mdcOptimal` |
| Proposition 1 | [Retain](../lean/CompletionCosts/Retain.lean) | `retainsEligible` |
| Proposition 1 | [Retain](../lean/CompletionCosts/Retain.lean) | `onlyEligible` |
| Proposition 1 | [Retain](../lean/CompletionCosts/Retain.lean) | `retainAll` |
| Proposition 1 | [Retain](../lean/CompletionCosts/Retain.lean) | `retainedPenalty` |
| Theorem 2 | [Length](../lean/CompletionCosts/Length.lean) | `normalizedResidual` |
| Theorem 2 | [Length](../lean/CompletionCosts/Length.lean) | `normalizedOptimal` |
| Theorem 2 | [Length](../lean/CompletionCosts/Length.lean) | `normalizedUnique` |
| Theorem 2 | [Length](../lean/CompletionCosts/Length.lean) | `normalizedPositive` |
| Theorem 2 | [Length](../lean/CompletionCosts/Length.lean) | `normalizedGlobal` |
| Theorem 3 | [Metric](../lean/CompletionCosts/Metric.lean) | `faceResidual` |
| Theorem 3 | [Metric](../lean/CompletionCosts/Metric.lean) | `closestFace` |
| Theorem 3 | [Metric](../lean/CompletionCosts/Metric.lean) | `positiveFace` |
| Theorem 5 | [Projection](../lean/CompletionCosts/Projection.lean) | `projectionBound` |
| Theorem 5 | [Projection](../lean/CompletionCosts/Projection.lean) | `placementDiameter` |
| Theorem 5 | [Matching](../lean/CompletionCosts/Matching.lean) | `matchingLower` |
| Theorem 5 | [Matching](../lean/CompletionCosts/Matching.lean) | `matchingUpper` |
| Theorem 5 | [Matching](../lean/CompletionCosts/Matching.lean) | `splitMoveBounds` |
| Theorem 5 | [Matching](../lean/CompletionCosts/Matching.lean) | `matchingApprox` |
| Theorem 6 | [Quartet](../lean/CompletionCosts/Quartet.lean) | `quartetJoint` |
| Theorem 6 | [Quartet](../lean/CompletionCosts/Quartet.lean) | `quartetCertificate` |
| Theorem 6 | [Quartet](../lean/CompletionCosts/Quartet.lean) | `quartetMovement` |
| Theorem 6 | [Quartet](../lean/CompletionCosts/Quartet.lean) | `quartetTriples` |

## Topology and lineages

The model represents rooted binary trees by leaves and joins, with distinct leaf labels. A restriction intersects all clades with the observed set and removes the empty set. Repeated intersections are identified. The ingroup at an observed anchor represents the unrooted problem, with the external anchor omitted from the sides. The full ingroup corresponds to a pendant edge, so it is excluded from `splitSides`.

`coverBound` compares maximal clades with any cover by contained clades. `restrictionBound` projects a cover to the observed labels. `insertionChoice` and `graft` realize the leaf insertion used by `insertOptimal`. `completionTrans` composes restrictions. `lineageAttains` iterates the construction and uses the lower bound. `lineageOne` then forces an eligible split to occur in a simultaneous optimum. `retainedPenalty` proves the minimum penalty for omitted reference splits. `lineageIdentity` proves the counting formula used by the batched implementation. The proof of the single-leaf rule and the batched algorithm in the paper give the same optimum, potentially with different minimizing trees.

## Lengths and geometry

`normalizedResidual` gives the exact excess for any equal-total competitor on the chosen support. `normalizedGlobal` compares supports that have the same size and retain nested subsets of the positive reference entries. `positiveFace` uses an injective coordinate representation, an ambient squared-distance bound, the reference segment, and feasible extensions from the face. The cardinality of the positive support characterizes strict binary points in the application. The paper justifies the hypotheses for BHV orthants with variable lengths.

## Search bounds

`matchingApprox` fixes the common splits and compares the cost of its bijection with every competing matching. `projectionBound` controls projected split omissions, and `placementDiameter` bounds the separation of any surviving pair of restrictions. `quartetJoint` assumes realizability of edge assignments, `quartetCertificate` assumes the loss partition and `quartetMovement` assumes the pairwise separation inequality. `quartetTriples` proves the block-size estimate for the path between placements. The manuscript derives these hypotheses for leaf insertion and gives the size bounds for the searches. The executable examples use independent objective calculations.
