# Source and prior-work audit

## Target and duplicates

The target is `wawerka2021.1`, with `wawerka2022.1` its full-paper duplicate: the complexity of optimal displayed trees under deep-coalescence cost on tree-child species networks. These two catalogue rows are one mathematical question and have one submission directory.

The existing work on `wawerka2021.2` / `wawerka2022.2` (repository PR 43) is excluded. The 2022 full paper already develops the duplication-cost extension, so no new solution of `wawerka2021.5` is claimed. We also exclude independent-lineage-routing MDC questions from this result.

## Primary sources and conventions

The original 2021 article was checked directly, and the complete 2022 article was read from the catalogue paper collection during integration on 30 November 2026. Their repeated-label convention, signed equation and single global displayed-tree choice match the construction. No change to the source event model is used.

1. **Wawerka, Dąbkowski, Rutecka, Mykowiecka, Górecki (2021).** *Conflict Resolution Algorithms for Deep Coalescence Phylogenetic Networks*, WABI 2021, LIPIcs 201, 17:1–17:21. [DOI](https://doi.org/10.4230/LIPIcs.WABI.2021.17). [Open PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol201-wabi2021/LIPIcs.WABI.2021.17/LIPIcs.WABI.2021.17.pdf).

   Page 17:3 explicitly permits repeated species labels in a gene tree. Page 17:4, equation (1), defines the score as the sum over gene edges of mapped species-path length minus one. The draft uses this exact integer formula, including its behavior when parent and child images coincide. No invariance of DC under a network modification is assumed.

2. **Wawerka et al. (2022).** *Embedding gene trees into phylogenetic networks by conflict resolution algorithms*, Algorithms for Molecular Biology 17:11. [DOI](https://doi.org/10.1186/s13015-022-00218-8). [Open full text](https://link.springer.com/article/10.1186/s13015-022-00218-8). [PMC copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC9119282/).

   The “Trees and networks” section explicitly allows MUL gene trees. Lemmas 6–7 give the relationship between switching choices and full-taxon displayed trees in a tree-child network. The ODT-DC discussion leaves the tree-child complexity unresolved. The full paper settles the duplication-cost extension, which is therefore not treated as a new open problem here.

3. **Dahlhaus, Johnson, Papadimitriou, Seymour, Yannakakis (1994).** *The complexity of multiterminal cuts*, SIAM Journal on Computing 23(4):864–894. [DOI](https://doi.org/10.1137/S0097539792225297).

   The reduction uses the classical NP-completeness of unweighted three-terminal cut, equivalently terminal-fixing three-coloring with a budget on differently colored edges. The separation-cut/coloring equivalence is proved in the manuscript. The hardness theorem is cited background, not a new Lean axiom.

## Novelty and prior-work limits

The source papers, the repository's existing question directories, and targeted searches on 29–30 November 2026 for ODT-DC, tree-child displayed-tree deep-coalescence hardness, and the 2022 full-paper title were checked during this work. No existing proof of the stated tree-child hardness result was found. This is a targeted audit, not a claim to exhaustive literature coverage or source-author endorsement. The original authors have not been contacted.

The new contribution is a concrete normal temporal tree-child construction with full taxon coverage, an exact gene-edge DC identity, a switching-by-switching threshold gap, and polynomial output counts. General-network ODT hardness is existing background and is not presented as new. Multi-copy gene trees are essential to this construction; no claim is made for the singly labeled restriction.

## Formalization boundary

The verified Lean development defines the literal network, switching, contracted species-tree term, its root paths, the gene-tree term, and the signed DC score. It proves the reduction equivalence from those definitions. It does not encode Turing machines, NP, the published switching characterization, or the historical hardness theorem. Those two cited background theorems convert the proved finite construction into the manuscript's complexity conclusion. This is stated explicitly in the manuscript and metadata.
