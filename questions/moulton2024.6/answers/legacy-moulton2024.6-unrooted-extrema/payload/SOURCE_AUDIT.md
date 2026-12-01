# Primary-source and novelty audit

Audit date: **30 November 2026**. Catalogue question: **moulton2024.6**. Result status: **Partial** for the broad question, with the four Pauplin–FP extrema claimed.

## Primary sources actually read

1. Moulton, Spillner and Wicke (2024), *Phylogenetic Diversity Indices from an Affine and Projective Viewpoint*, DOI [10.1007/s11538-024-01332-x](https://doi.org/10.1007/s11538-024-01332-x). The publisher full text was read, especially §§6–8. Section 8 explicitly refers to Wicke–Steel §6 for further index comparisons. This package does not claim general split-system bounds or solve all requested directions.
2. Wicke and Steel (2020), *Combinatorial properties of phylogenetic diversity indices*, DOI [10.1007/s00285-019-01438-0](https://doi.org/10.1007/s00285-019-01438-0). The [author-hosted full PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/wicke.pdf) was read at §§2.1, 2.3, 5.1–5.4 and 6. Equation (19) gives the coefficient `1/(2 product(degree−1))`; §5.3 gives `1/(2c)`. Section 6 asks both about nonbinary extensions and extreme comparisons of the new unrooted indices. **Rooted binary ratios and total-length differences are already established in Theorems 1 and 3.** The manuscript explicitly credits these, including the half-coefficient relationship, rather than presenting the underlying extremal calculation as new.
3. Manson and Steel (2023), *Spaces of Phylogenetic Diversity Indices: Combinatorial and Geometric Properties*, DOI [10.1007/s11538-023-01183-y](https://doi.org/10.1007/s11538-023-01183-y). Publisher full text and Corollary 9 were checked. It explicitly discusses extending rooted FP–ES coincidence to nonbinary trees. **This part of the older research direction is already answered in literature and was excluded.** Its diversity-index space concerns rooted trees, not the exact pair of unrooted comparisons treated here.

## Search coverage

Both available search systems were used, with primary sources retained for mathematical claims. Queries included:

- `"Wicke" "Steel" "non-binary" "Fair Proportion"`
- `"unrooted" "diversity indices" "Pauplin" ratios`
- `"unrooted" "Equal Splits" "coincide"`
- `"unrooted" "Fair Proportion" "ratio"`
- `"Pauplin" "indices" "star"`
- `"Wicke" "Steel" "2020" "non-binary" "ratio"`
- `"Pauplin" "Fair Proportion" "extremal"`
- `"Pauplin" "11/160"`
- `"unrooted" "Fair Proportion" "maximal differences"`

The searches returned the original paper, its thesis/preprint versions, the 2023 rooted-space paper and the 2024 affine/projective paper. No inspected primary follow-up states the four all-order comparisons for the unrooted Pauplin/FP pair. This is a bounded search; absence from results is not a guarantee of originality or independent priority.

## Exact relationship with the source question

We use the **complete unrooted FP index**, not the pendant-edge-modified FP index, and the Pauplin index of Wicke–Steel §5.2. Degree-two vertices are excluded, as in their phylogenetic-tree definition. Multifurcations are allowed without a degree cap. Tree lengths are nonnegative with positive total length; the exact same suprema are proved for strictly positive lengths. Molecular-clock constraints and score-ranking implications are not asserted.

The proof is a concise application of the source linear coefficient viewpoint: each split row has side size `c` and the corresponding tree path allocation product `q`. The only degree-sensitive estimate is `q≤2^(c−1)`, proved from the actual retained off-path trees. Every sharp pair is constructed as a genuine tree, and the positive-length passage is explicit.

## Formal boundary

Lean uses an equivalent inductive tree representation along a marked leaf–edge path. It does not import an axiom asserting the coefficient bound. The two coefficient functions are defined by the original degree-product and split-side formulas; the original distance-pair identity is background from Wicke–Steel and is also checked independently on graphs. No conversion from a separate graph library is formalized. Every numbered new mathematical statement has source proof targets. The Python verifier, library refinement, publication novelty and finite enumeration are not Lean theorems.
