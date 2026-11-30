# Exact singleton distance sets: characterization and algorithms

**Status: Claimed mathematical supplement, Lean draft uncompiled.**

This is a continuation of PR #460 for question bordewich2016-reconstructing.3, not another question.

## Exact characterization

For positive symmetric singleton distance sets in the original ultrametric binary tree-child network model (strictly positive tree arcs and exact equality of all simple up-down path-length sets), the following are equivalent:

1. The data are realized by such a tree-child network.
2. The data are realized by a positive-edge rooted binary ultrametric tree.
3. Every three distinct taxa have one strictly smaller distance and two equal larger distances.

**Network to tree.** Choose one incoming arc at each reticulation. This yields a spanning rooted arborescence. Every internal vertex retains its tree child and hence does not become an unlabeled leaf. Suppressing unary vertices gives a rooted binary tree. Every compressed edge contains a strictly positive tree arc: an edge out of a branching vertex either is a positive tree arc or goes to a reticulation whose unique child is a tree vertex or leaf, with a positive next arc. Equidistance is preserved, and each displayed-tree path is an up-down network path. Exact singleton data force equality of every displayed-tree pair distance.

**Strict to tree.** Let M be the maximum distance. The relation x~y iff x=y or d(x,y)<M is an equivalence by the ultrametric inequality. A maximum pair gives at least two classes; three classes give a forbidden equilateral triple, so there are exactly two. Recursively realize each class and join under a root of height M/2. Both child heights are strictly smaller, making all edges positive and distances exact.

## Deletion algorithms

Let H(d) be the 3-uniform hypergraph of forbidden triples. A deletion set K is feasible if and only if it intersects every hyperedge of H(d). Thus minimum taxon deletion is exactly minimum 3-Hitting Set.

An exact O(3^k n^3) arithmetic/comparison algorithm finds a bad triple and branches on deleting each of its three taxa; when none remain, construct the positive binary tree as above. A 3-approximation greedily selects disjoint forbidden triples and deletes all their taxa. Any optimum deletes at least one taxon of each selected triple, while the algorithm deletes three. If fewer than two taxa remain, retaining an arbitrary positive pair only reduces deletion cost.

The general multivalued input problem is NOT resolved by this characterization. The original PR #460 provides NP-hardness and a Unique-Games-conditional (2-epsilon) deletion approximation barrier.

## Literature and novelty boundary

Bordewich and Tokac (2016), DOI 10.1016/j.dam.2016.05.011, define the original exact distance-set model.
Sidiropoulos, Dingkang Wang and Yusu Wang (SODA 2017), DOI 10.1137/1.9781611974782.43, already proved the generic ultrametric outlier 3-approximation, and used the triple-hitting idea.
Francis and Moulton (J. Theor. Biol. 446, 2018, 160-167), DOI 10.1016/j.jtbi.2018.03.011, and Pons, Semple and Steel (J. Math. Biol. 78, 2019, 899-918), DOI 10.1007/s00285-018-1296-9, study tree-child support trees.

Novelty claimed here is limited to the exact singleton/strict-positive binary network transfer and its rigorous algorithmic consequences. No priority guarantee is claimed.

## Verification boundary

Independent exact tests passed on 1,479 rational matrices, 23,533 retained subsets, 14,990 binary witnesses, 9,961 budget decisions, 1,479 greedy outputs, and all 1,098 small hardness-reduction graphs.

The included Lean source proves the finite hypergraph equivalence and a disjoint-packing lower certificate. The support-tree, dendrogram, exact algorithm complexity and full tree-child bridge remain detailed mathematical proofs, NOT Lean-kernel-verified declarations. The Lean supplement is uncompiled; no kernel/Comparator/NanoDa run, no external Palomar submission.
