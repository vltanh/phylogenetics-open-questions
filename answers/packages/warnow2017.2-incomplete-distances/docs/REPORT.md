# Formal scope of the incomplete-distance guarantees

The [manuscript](paper.pdf) concerns positive binary trees. [Model.lean](../lean/IncompleteDistance/Model.lean) represents an unrooted tree by the hierarchy below the neighbor of a specified leaf. The anchor edge is the height of the full remaining set. Every proper nested pair has strictly increasing height toward the leaves. When the inner clade is nonsingleton, the height difference must be at least the stated gap. The parameter zero permits arbitrarily short positive edges.

A pair is observed if either orientation occurs in the finite mask. The noise condition checks every ordered distinct pair marked this way, without restricting missing entries. The component theorem uses symmetry to traverse a witnessed edge in either direction.

## Statement map

The [Solution](../lean/palomar/IncompleteDistance/Solution.lean) restates the independent [Challenge](../lean/palomar/IncompleteDistance/Challenge.lean) under `IncompleteDistanceChallenge`.

| Manuscript claim | Declaration | Formal content |
|---|---|---|
| Theorem 1, universal masks | `universalMask` | Exact agreement on the mask forces equal hierarchies for all valid trees exactly when the missing graph is a matching. |
| Theorem 1, quartet rule | `matchingQuartet` | On a quartet containing the anchor, the noisy comparison gives the complete exact decision below λ/4. |
| Theorem 1, stability | `matchingUnique` | Trees meeting the gap and fitting the same observations below λ/4 have equal hierarchies. |
| Theorem 1, missing coordinate | `matchingSharp` | A common symmetric input at λ/4 fits conflicting topologies for every nonempty missing matching. |
| Theorem 1, complete data | `completeSharp` | Both uniqueness below λ/2 and ambiguity at equality hold for every admissible size and anchor. |
| Theorem 2, sparse topology | `anchorComponents` | Exactly the true clades occur as threshold components, including singletons and the root. |
| Theorem 2, observed heights | `anchorHeight` | The anchored similarity of each observed nonanchor pair has error at most 3ε/2. |
| Theorem 2, sparse sharpness | `anchorSharp` | A common seven-pair mask covers both distinct five-leaf hierarchies at error λ/3. |
| Theorem 2, exact weights | `anchorExactWeights` | On a fixed topology with all anchor distances, coverage is equivalent to identification of every height among positive assignments. |
| Theorem 3, competing explanation | `anchorCompetitor` | Below λ/6 a positive binary competitor fitting the same input must share the true topology. Coverage and the prescribed gap apply only to the true tree. |
| Theorem 3, sharpness | `competitorSharp` | At λ/6 a single symmetric input fits two topologies with the same gap bound. The mask covers the true tree and fails to cover the competitor. |
| Corollary 4, observed certificate | `anchorCertificate` | If an exact covered fit on a submask, after a common pendant extension, has internal gap greater than 3ε, every positive binary fit on the full mask has its topology. |
| Corollary 4, boundary | `certificateSharp` | The exact data of a covered tree admit an uncovered competitor at one third of the gap. |

## Proofs and boundaries

[Hierarchy](../lean/IncompleteDistance/Hierarchy.lean) constructs common ancestors as least containing clades. A third leaf lies outside the ancestor of a pair precisely when that pair is the close pair in the corresponding rooted triple. [Quartet](../lean/IncompleteDistance/Quartet.lean) bounds the errors of each available sum and proves the comparison in each missing-sum case. The hierarchy argument uses the leaves excluded by the triples. The manuscript describes the equivalent BUILD recursion and its implementation.

[Separation](../lean/IncompleteDistance/Separation.lean) implements the parameter table in Theorem 1 for all positions of the anchor relative to the omitted pairs. [Extend](../lean/IncompleteDistance/Extend.lean) uses a spare taxon to add leaves while preserving the absolute differences on observed pairs. At the anchor this inserts a root, and elsewhere it replaces a tip by a cherry.

[Anchor](../lean/IncompleteDistance/Anchor.lean) proves connectivity inside a true clade and exclusion of edges crossing its boundary at a suitable threshold. At any threshold an eligible edge connects its whole ancestor clade. This yields the reverse inclusion by maximality. The manuscript gives the tie-breaking and sorting argument, disjoint-set costs and the propagation of height errors to clipped edge lengths. [Weights](../lean/IncompleteDistance/Weights.lean) recovers heights where witnesses exist and varies a missing height toward its parent otherwise. The general lower bound on the number of observations uses the rank argument in the paper.

[Competitor](../lean/IncompleteDistance/Competitor.lean) transfers connections within each true child to one side of the competing split and descends through the hierarchy. [AnchorSharp](../lean/IncompleteDistance/AnchorSharp.lean) constructs the covered and uncovered competitors, checks their pair distances and distinguishes their clades. The exact result for competitors of arbitrary degree is the cited triplet-cover theorem of Grünewald et al. The Lean comparison concerns binary competitors. For Corollary 4 the formal proof adds the common pendant shift to the competitor and applies the clade descent bound on the submask. The paper constructs the submask from the anchor and successful merge pairs and explains how to choose a shift for the fitted tree. The sampling calculations, executable implementations and experiments are outside Lean.

## Verification

The pinned Lake build passes. Local Comparator accepts the Solution with Lean, NanoDa and verified Con-Ron. The [audit](../lean/scripts/Audit.lean) imports every proof module and the Solution, including private declarations, checks `collectAxioms` against propositional extensionality, classical choice and quotient soundness, and requires every configured Solution target. The [synchronization check](../lean/scripts/sync_targets.py) compares the definitions and theorem signatures, the Comparator list and the audit imports. The [experiments](EXPERIMENTS.md) exercise the exact examples and reference estimators.

## Scope of the open question

Warnow asks for estimation and evaluation under different sources of missing distances. Coverage conditions and additive target distances give sharp mathematical guarantees. The controlled observations do not establish how the procedures perform on arbitrary missing patterns or pooled distances from different gene trees. For those data the behavior of the estimated dissimilarities and the coverage mechanism both require study.
