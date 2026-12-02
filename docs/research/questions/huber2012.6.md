# Determine a complexity upper bound for unique 1-nested realization

`huber2012.6` · Section 8 (Discussion), p. 735. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/paper.pdf#page=22) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/questions.toml#L67)

Is it NP-complete to decide whether an arbitrary set of 1-nested trinets encodes a 1-nested network?

Deciding existence for sparse binary level-one trinet input is NP-complete. A draft on GitHub places the question of exactly one 1-nested realization in DP and decides it in $84^h$ times polynomial time for $h$ missing cells. The conjectured NP-completeness of uniqueness remains open.

## Results and evidence

- **Exact counting of 1-nested realizations from incomplete trinet tables** (partial answer). Exactly one 1-nested realization is in DP and is tractable for bounded missing-cell count. Membership in NP and the conjectured NP-completeness do not follow. [Answer](../../../answers/answer--huber2012.5-sparse-completion.json) · [Scope record](../../../relationships/huber2012.6--answer--huber2012.5-sparse-completion.json)

Proofs and source comparisons are in [huber2012.5-sparse-completion/README.md](../../../answers/packages/huber2012.5-sparse-completion/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 22.
