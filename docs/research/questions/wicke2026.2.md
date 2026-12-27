# Exact edge-μ medians of rooted level-one networks

An exact weighted edge-μ median can be found over all simple rooted binary level-one networks on the common labels, including nested cycles, root galls and triangles. The search chooses the tree of blobs, hybrid exits and side orders jointly. It uses O(4^n K³) row combinations and O(3^n K²) stored rows, where K is one plus the number of distinct input vectors times a bound on their coordinate bit length. Ordinary multifurcations outside cycles are optional.

The rooted dissimilarity uses the tagged multiset of Maxfield, Xu and Ané. Lean proves the tagged-vector uniqueness lemma, loss identities, subset recurrence for optimal chain values, exact compression and optimality for finite search plans, and a per-support state bound. The paper derives the network decomposition, the exhaustive plan and the time and space bounds. Semi-directed root uncertainty lies outside this result.

[Paper](../../../answers/packages/wicke2026.2-edge-mu-consensus/docs/paper.pdf) · [Proof map](../../../answers/packages/wicke2026.2-edge-mu-consensus/docs/FORMALIZATION.md)
