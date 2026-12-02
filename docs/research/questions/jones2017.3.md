# Calibrate pairwise partition priors on forests

`jones2017.3` · Section 9 (Discussion), p. 466. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/jones2017/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/jones2017/questions.toml#L18)

Find good ways to construct sensible prior distributions on the space of all clusterings that reflect taxonomists' expert knowledge, so that a program like STACEY can use it in species delimitation.

A draft on GitHub calibrates expert pairwise probabilities exactly when the specified pairs form a forest, and gives an exact sampler for the resulting distribution on partitions. Dense constraints and implementation in STACEY remain open.

## Results and evidence

- **Exactly calibrated expert partition priors on forests** (partial answer). Exact calibration and sampling for forest-structured expert pairwise probabilities on partitions. Dense expert information and STACEY integration are outside the construction. See answers/packages/brejova2017.2-source-comparisons/README.md. [Answer](../../../answers/answer--jones2014.3-calibrated-forest-priors.json) · [Scope record](../../../relationships/jones2017.3--answer--jones2014.3-calibrated-forest-priors.json)

Proofs and source comparisons are in [brejova2017.2-source-comparisons/README.md](../../../answers/packages/brejova2017.2-source-comparisons/README.md), [jones2014.3-calibrated-forest-priors/README.md](../../../answers/packages/jones2014.3-calibrated-forest-priors/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 20.
