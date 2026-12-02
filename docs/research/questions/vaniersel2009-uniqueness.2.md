# Optimize level-one consistency on arbitrary rooted triplet sets

`vaniersel2009-uniqueness.2` · Section 7 (Open Problems), p. 620. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/vaniersel2009-uniqueness/paper.pdf#page=24) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/vaniersel2009-uniqueness/questions.toml#L29)

Can the $O(m4^n)$ running time of the exact algorithm for level-1 networks consistent with a maximum number of triplets be improved?

A draft on GitHub constructs a maximum-consistency binary level-at-most-one network in $O(4^n+m)$ word operations and $O(3^n)$ working words for $n$ taxa and $m$ distinct rooted triplets. Unit observation weights recover the source’s objective, including sparse and inconsistent inputs.

## Results and evidence

- **Exact maximum-weight triplet consistency** (resolution). Theorem 2 of the draft answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks constructs a maximum-consistency level-at-most-one network in $O(4^n + m)$ word operations and $O(3^n)$ working words for arbitrary input sets. Unit weights specialize the signed objective to the source question. See answers/packages/vaniersel2009-uniqueness.2-3-scope/README.md. [Answer](../../../answers/answer--vaniersel2009-uniqueness.4-optimal-weighted-networks.json) · [Scope record](../../../relationships/vaniersel2009-uniqueness.2--answer--vaniersel2009-uniqueness.4-optimal-weighted-networks.json)

Proofs and source comparisons are in [vaniersel2009-uniqueness.2-3-scope/README.md](../../../answers/packages/vaniersel2009-uniqueness.2-3-scope/README.md), [vaniersel2009-uniqueness.4-optimal-weighted-networks/README.md](../../../answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks/README.md).

Source-page evidence for this comparison: full normalized quotation; unique page location. Physical PDF page(s): 24.
