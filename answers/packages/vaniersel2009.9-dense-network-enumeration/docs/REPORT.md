# Scope and verification

[Van Iersel et al.](https://arxiv.org/abs/0707.2890) ask in Section 5, item 4, for all witnesses of a dense rooted-triplet input at level two. Section 2 requires at least three outgoing arcs per nontrivial blob. A consistent triplet has an embedding using at most one incoming arc of each reticulation, so these choices extend to a switching. Conversely a switched triplet gives an embedding.

## From graph to candidate sets

The [network definitions](../lean/DenseEnumeration/Defs.lean) use finite sets of arcs and a topological ranking. The [block argument](../lean/DenseEnumeration/Block.lean) finds a cut vertex separating each outside vertex from the root blob. The [path lemmas](../lean/DenseEnumeration/Paths.lean) show that no arc enters that blob from outside. The [home proof](../lean/DenseEnumeration/Homes.lean) uses the last root or reticulation entry on a path. Induction on topological rank transfers reachability from that entry to every switching.

The [cluster proof](../lean/DenseEnumeration/Clusters.lean) works with a well-formed displayed profile even when it is sparse and the witness is not reduced. It proves the successive SN property for homes and the nested-difference property for comparable vertices of the root blob. The [counting lemmas](../lean/DenseEnumeration/Results.lean) use density to prove laminarity, generation by pairs and polynomial candidate bounds. The paper identifies the relevant comparable vertices on subdivided sides.

## From choices to ranks

The [plan](../lean/DenseEnumeration/Plan.lean) records empty families, atoms, alternatives and independent products. The [rank proof](../lean/DenseEnumeration/Rank.lean) splits disjoint alternatives into cumulative intervals. At a product, the first factor uses the remainder and the second uses the quotient. For exact costs a preceding split chooses the first child's share. The [cost proof](../lean/DenseEnumeration/Cost.lean) shows that labelled isomorphism preserves reticulation counts.

The hypothesis `Models` requires the assembly of derivations to be sound, exhaustive and injective up to labelled isomorphism. The enumeration theorem in Section 4 of the [paper](paper.pdf) establishes this by generator decomposition, the action on occupied sides, and the signed suffix recurrence. Its proof and analysis of the algorithm are outside the Lean theorem on plans. The [circuit statement](../lean/DenseEnumeration/Specification.lean) is a proposition without a formal proof. The [declaration list](../lean/palomar/DenseEnumeration/comparator.json) identifies the results checked by the kernels.

The [independent oracle](../checks/exact.py) uses degree-constrained DAGs on three taxa and an independent switching enumeration at level one. The [spectrum tests](../checks/spectrum.py) partition canonical labelled graphs from direct ranking by their observed indegrees. They compare this partition with the classes returned by the coefficient recurrence and examine selected ranks of larger examples.
