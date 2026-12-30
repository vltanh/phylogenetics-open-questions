# Treewidth of galled phylogenetic networks before and after moralization

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/GalledMinors/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

[Teo, Bastide and Ané (2025)](https://doi.org/10.1098/rstb.2023.0310) ask how moralization affects the treewidth of galled networks. Moralization preserves treewidth on every finite galled network with two parents and one child at each reticulation. Adding parent edges at any subset of the reticulations preserves the same width bounds. The common treewidth is unbounded even among binary temporal tree-child networks with contemporaneous leaves and a leaf below each hybrid. Allowing hybrid indegree d gives single-hybrid examples with underlying width two and moral width d.

## Why the width stays the same

A hybrid separates its proper descendants from the rest of the network. To add its parent edge, restrict a given tree decomposition to each side of that cut. On the outer side replace the hybrid by one parent. Join the resulting decompositions through a bag containing the hybrid and both parents. This bag has size three. A network with a hybrid already needs bags of at least that size.

The equality holds under the blob criterion of Teo, Bastide and Ané or the tree-arc condition on the parents. It allows arbitrary tree outdegrees. The unrestricted indegree example has a root of outdegree d. It is binary only at d = 2.

## Why the common width can be large

The binary construction uses a caterpillar with ports for ordered pairs. The backbone segment at index $i$, its ports and the hybrids indexed by $(i,j)$ form a connected branch set. An edge joins each pair of distinct branch sets. The resulting $K_n$ minor gives treewidth at least $n-1$ in the underlying and moral graphs. A hybrid has no hybrid descendant in this family.

For unrestricted indegree, the root has $d$ children. Each is a parent of the same hybrid and has a private leaf. The hybrid has a leaf child. Its parents become a clique under moralization, forcing width $d$ even though the underlying graph admits bags of size three.

## Verification

Lean proves the descendant cut criterion, the bag-tree Helly property, the clique-minor lower bound, width-preserving attachments, exact partial and full moralization bounds, the binary family with its minor certificates and both widths of the high-indegree family.

The formal definitions use the common-cycle characterization of membership in a nontrivial blob and recursive joins of finite bag trees. The biological interpretation, likelihood costs and independent elimination program lie outside the kernel proof.

See [credits](docs/CREDITS.md) for sources and attribution.
