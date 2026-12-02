# Bound the multistate extension when alphabet size can grow

`awasthi2012.3` · Section 5 (Discussion and Open Problems), p. 35. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/awasthi2012/paper.pdf#page=11) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/awasthi2012/questions.toml#L18)

Extend the additive-approximation results to non-binary alphabets, which requires a different approach since the bottom-up approach breaks down there and even perfect phylogeny is NP-hard.

A draft on GitHub shows that a uniform additive guarantee above the sum of observed state counts minus one per coordinate would imply $\mathrm P=\mathrm{NP}$ for unbounded alphabets, even if its slack is merely a fixed constant on perfect data. The case of a fixed alphabet with at least three states and growing excess remains open.

## Results and evidence

- **The unbounded-alphabet obstruction with constant slack on perfect inputs** (partial answer). Closes the unbounded-alphabet interpretation even with constant slack on perfect data. A uniform additive approximation for variable q at fixed alphabet size at least three remains unresolved. [Answer](../../../answers/answer--awasthi2012.3-alphabet-boundary.json) · [Scope record](../../../relationships/awasthi2012.3--answer--awasthi2012.3-alphabet-boundary.json)

Proofs and source comparisons are in [awasthi2012.3-alphabet-boundary/README.md](../../../answers/packages/awasthi2012.3-alphabet-boundary/README.md).

Source-page evidence for this comparison: quotation fragment found; verify full text. Physical PDF page(s): 11.
