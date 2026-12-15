# Likelihood over population tree forms

`cavallisforza1967.6` · Choice of promising forms, p. 557 · [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/cavallisforza1967/paper.pdf) · [Archived formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/cavallisforza1967/questions.toml#L39)

The joint product in the source is unbounded on every rooted binary form with at least three contemporary populations. It can assign equal coordinates to successive splitting points and let their separation shrink. Thompson’s observed-tip likelihood integrates over nonroot ancestral states and fits the root mean. The [published comparison](../../../answers/packages/cavallisforza1967.6-brownian-topology-search/README.md) gives the exact three-population threshold and describes local topology search.

A draft gives a global procedure for the observed-tip model. The scale fit reduces comparison to determinants. Distinct observations bound all competitive branch lengths, and each optimum is stationary on a face of the space of tree times. Polynomial tests identify the best faces, including ties. Repeated observations give unbounded likelihood.

[Manuscript](../../../answers/packages/cavallisforza1967.6-clock-search/docs/paper.pdf) · [Search and verification](../../../answers/packages/cavallisforza1967.6-clock-search/README.md) · [Scope](../../../relationships/cavallisforza1967.6--answer--cavallisforza1967.6-clock-search.json)
