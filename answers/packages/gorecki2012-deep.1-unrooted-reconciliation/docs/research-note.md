# Both roots under deep coalescence: research checkpoint

This is the initial research checkpoint, retained to document the route and the
failed shortcut. The mathematical hull and joint-root reductions below have
since been proved in Lean; the current scope is in `../README.md` and the seven
theorems of `paper.pdf`. The complete Python refinement remains unverified, and
the catalogue question's linear-time target remains open.

## Target and scope

Górecki and Eulenstein (2012), *Deep Coalescence Reconciliation with Unrooted
Gene Trees: Linear Time Algorithms*, §4, asks to extend reconciliation to both an
unrooted gene tree and an unrooted species tree. The current route assumes binary
trees on the same set of distinct leaf labels, one gene copy per species. The
number of taxa is unbounded. Multiple copies, missing species, and multifurcations
require separate treatment and are not included in this checkpoint.

Primary original paper: <https://bioputer.mimuw.edu.pl/gorecki/urc/dc.pdf>.

## Known ingredient, not a new result

Yu, Warnow, and Nakhleh (2011), Lemma 4 and Theorem 2, prove simultaneous
attainment of the minimum number of maximal pure clades over a compatible rooted
species cluster system. If `K_G(A)` counts the maximal unrooted gene clades
contained in the proper species cluster `A`, then

    min over gene roots XL(G_root, S_root)
        = sum over proper species clades A of (K_G(A) - 1).

An attaining gene root exists, and the 2012/2013 rooting algorithms find it in
linear time. The present work must not relabel this theorem as novel.

Primary source: <https://www.cs.utexas.edu/~tandy/YuWarnowNakhleh-JCB.pdf>.

## Candidate new reduction

For nonempty proper `A`, put `B = L \ A`. Let `H_G(B)` be the number of edges
in the smallest connected subtree spanning `B`, counting the original unrooted
edges, including degree-two vertices retained inside that subtree. Then

    K_G(A) = H_G(B) - 2 |B| + 3.

The complement of that hull consists of maximal pure-A pendant subtrees. Each
such subtree with `a` leaves has `a-1` internal vertices; subtracting its internal
vertices from the `n-2` internal vertices of the original binary tree proves the
identity. For singleton `B`, the hull is a single vertex with no edges and the
formula gives `K_G(A)=1`.

This turns all directed species-edge weights into Steiner-hull queries in one
fixed gene tree. The score for a root placed on a species edge is the sum of the
weights oriented away from that root, counting both sides of the root edge. At
a degree-three species vertex with incident leaf regions `A,B,C`, moving the root
from the C-side edge to the A-side edge changes the optimum score by

    (K_G(B union C)-1) - (K_G(A union B)-1).

Thus one species-tree traversal computes all root scores after all directed-side
weights have been obtained.

## Candidate O(n log n) implementation

Root the gene tree at an existing vertex. In DFS leaf order, the length of the
cyclic tour through a nonempty leaf subset is twice its Steiner-hull length.
Compute the selected and complementary cyclic-tour aggregates for every species
subtree by merging sparse segment trees over this fixed leaf order. Each node
stores first/last selected leaves and the sum of successive distances, together
with the same fields for unselected leaves. Empty selected intervals have their
complement aggregate from a precomputed full-interval table. Each singleton
allocates O(log n) nodes. Every merge of two nonempty nodes destroys one existing
node, so all disjoint-subtree merges together use O(n log n) work and space.
Distance queries use a conventional constant-time LCA oracle after linear
preprocessing. The final species-root scan and recovery of an attaining gene root
are linear.

The segment-tree complexity and metric identity still require independent
verification and precise formal coverage. They must not be described as
Lean-verified until those obligations have actually been discharged.

## Failed shortcut

It is false that some jointly optimal pair of roots can always be placed beside
the same leaf. For

    G = (((a,b),(c,d)),((e,f),(g,h)))
    S = (((a,c),(b,d)),((e,g),(f,h)))

central roots attain four extra lineages, whereas every common pendant root has
score at least five. This exact computation must be checked by the independent
enumerator and is not currently a formal theorem.

## Literature audit as of this checkpoint

The 2013 *Unrooted Tree Reconciliation: A Unified Approach* and 2020 *Exact
median-tree inference for unrooted reconciliation costs* keep the species tree
rooted. The 2020 *A Linear-Time Algorithm for the Isometric Reconciliation of
Unrooted Trees* handles both trees unrooted but uses exact branch-length isometry,
not the deep-coalescence criterion. These do not by themselves close the target.
Novelty of the all-side hull algorithm remains subject to continued audit.
