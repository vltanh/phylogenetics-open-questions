# Exact quarnet consensus on semi-directed level-1 networks

An exact subset algorithm minimizes weighted disagreement with induced triangle-free quarnet frequencies over simple binary semi-directed level-1 networks. It chooses the tree of blobs, hybrid arms and circular orders jointly. A reverse pass computes the minimum extra votes needed for each view to occur in an optimum, within O(n⁴ 5ⁿ) operations and O(n⁴ + 4ⁿ) words after tabulation. The decision problem is NP-complete even for four networks on a common gall.

The inputs share labels and may have different topologies. The method includes trees and excludes triangles and higher-level networks. It returns a semi-directed consensus without estimating a historical root.

[Paper](../../../answers/packages/wicke2026.3-quarnet-consensus/docs/paper.pdf) · [Proof map](../../../answers/packages/wicke2026.3-quarnet-consensus/docs/FORMALIZATION.md)
