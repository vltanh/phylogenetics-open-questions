# Optimize weighted triplets with mandatory exclusions at level two

`vaniersel2009.13` · Section 5, item 7, p. 679. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/vaniersel2009/paper.pdf#page=13) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/vaniersel2009/questions.toml#L152)

Is there scope for attaching a confidence measure to each input triplet and optimizing on that basis, related to excluding certain triplets from the output network?

A draft on GitHub gives an exact constructive algorithm for rational triplet confidence weights and hard exclusions on binary networks at level at most two. It detects infeasibility and also applies at each fixed level cap. The bit lengths of the supplied weights affect arithmetic cost.

## Results and evidence

- **Exact maximum-weight triplet consistency** (resolution). Theorem 3 and Corollary 4 of the draft answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks construct an optimal network for given rational confidence weights and hard triplet exclusions or detect infeasibility, including all inputs under the level-two conventions in the source. Larger weight bit lengths increase arithmetic cost. See answers/packages/vaniersel2009-uniqueness.2-3-scope/README.md. [Answer](../../../answers/answer--vaniersel2009-uniqueness.4-optimal-weighted-networks.json) · [Scope record](../../../relationships/vaniersel2009.13--answer--vaniersel2009-uniqueness.4-optimal-weighted-networks.json)

Proofs and source comparisons are in [vaniersel2009-uniqueness.2-3-scope/README.md](../../../answers/packages/vaniersel2009-uniqueness.2-3-scope/README.md), [vaniersel2009-uniqueness.4-optimal-weighted-networks/README.md](../../../answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 13.
