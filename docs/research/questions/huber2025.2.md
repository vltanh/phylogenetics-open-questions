# Reconstructing the tree of blobs in quadratic time

A branch tournament and an adjacency update recover the reduced tree of blobs from a quadratic number of quarnets in quadratic time. Only the split or absence of a split is used.

The input is a binary semidirected network of arbitrary level. Reading the split of a requested quarnet has unit cost. The Lean program counts exact requests. The paper implements each insertion in linear time using adjacency lists.

[Paper](../../../answers/packages/frohn2025.1-blob-query-complexity/docs/paper.pdf) · [Proof map](../../../answers/packages/frohn2025.1-blob-query-complexity/docs/FORMALIZATION.md)
