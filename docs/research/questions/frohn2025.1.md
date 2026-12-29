# Quadratic reconstruction of the tree of blobs from quarnet splits

For a binary semidirected network of arbitrary level on n ≥ 4 taxa, an adaptive algorithm recovers the reduced tree of blobs with at most ⌊(n−3)(3n−7)/4⌋ quarnet-split queries. Any deterministic exact algorithm needs at least ⌈n(n−1)/12⌉ such queries in the worst case. With indexed labels and constant-time split access, an adjacency implementation takes quadratic time and linear working space.

Each response gives the nontrivial split or reports its absence. Lean proves the rooted graph correspondence, reconstruction and query bounds. The paper gives the semidirected reduction and the adjacency implementation cost. Inference from shared gene trees additionally requires local identification and independence across loci for each coordinate.

[Paper](../../../answers/packages/frohn2025.1-blob-query-complexity/docs/paper.pdf) · [Proof map](../../../answers/packages/frohn2025.1-blob-query-complexity/docs/FORMALIZATION.md)
