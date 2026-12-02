# Count 1-nested completions with few missing triples

`huber2012.5` · Section 8 (Discussion), p. 735. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/paper.pdf#page=22) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/huber2012/questions.toml#L60)

Is there an Aho-type algorithm to decide whether an arbitrary (not necessarily dense) set of 1-nested trinets encodes a 1-nested network, and can it be adapted into Min-Cut type algorithms for building 1-nested networks from trinet sets?

A draft on GitHub counts and constructs binary and nonbinary 1-nested realizations when $h$ three-taxon cells are missing, with counting time $84^h$ times a polynomial in the input size. This also tests uniqueness within the stated class. The proposed polynomial Aho-type and Min-Cut reconstructions remain open.

## Results and evidence

- **Exact counting of 1-nested realizations from incomplete trinet tables** (partial answer). Constructs every binary or nonbinary 1-nested realization in fixed-parameter total counting time for h missing triples and decides uniqueness relative to that class. The polynomial Aho-type and Min-Cut targets are open. [Answer](../../../answers/answer--huber2012.5-sparse-completion.json) · [Scope record](../../../relationships/huber2012.5--answer--huber2012.5-sparse-completion.json)

Proofs and source comparisons are in [huber2012.5-sparse-completion/README.md](../../../answers/packages/huber2012.5-sparse-completion/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 22.
