# Improve rooted triplet optimization and identify a base-two special case

`vaniersel2009-uniqueness.3` · Section 7 (Open Problems), p. 620. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/vaniersel2009-uniqueness/paper.pdf#page=24) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-network/vaniersel2009-uniqueness/questions.toml#L36)

Can the $O(3^n(n^2 + m))$ exact algorithm for maximum consistent trees be improved?

A draft on GitHub constructs a maximum-consistency tree on arbitrary rooted triplets in $O(3^n+m)$ word operations and $O(2^n)$ working words. A second draft on GitHub attains exponential base two for a fixed number of outgroup types and recovers an optimal tree in that class.

## Results and evidence

- **Exact maximum triplet consistency with boundedly many outgroup types** (extension). For fixed q outgroup types, the algorithm attains exponential base two on all unit inputs in the class and recovers an optimal tree. The general question already has a claimed resolution from the draft answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks with exponential base three. [Answer](../../../answers/answer--vaniersel2009-uniqueness.3-outgroup-types.json) · [Scope record](../../../relationships/vaniersel2009-uniqueness.3--answer--vaniersel2009-uniqueness.3-outgroup-types.json)
- **Exact maximum-weight triplet consistency** (resolution). Theorem 2 of the draft answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks constructs a maximum-consistency tree for every triplet set in $O(3^n + m)$ word operations and $O(2^n)$ working words, improving the polynomial factor in Wu’s bound. See answers/packages/vaniersel2009-uniqueness.2-3-scope/README.md. [Answer](../../../answers/answer--vaniersel2009-uniqueness.4-optimal-weighted-networks.json) · [Scope record](../../../relationships/vaniersel2009-uniqueness.3--answer--vaniersel2009-uniqueness.4-optimal-weighted-networks.json)

Proofs and source comparisons are in [vaniersel2009-uniqueness.2-3-scope/README.md](../../../answers/packages/vaniersel2009-uniqueness.2-3-scope/README.md), [vaniersel2009-uniqueness.3-outgroup-types/README.md](../../../answers/packages/vaniersel2009-uniqueness.3-outgroup-types/README.md), [vaniersel2009-uniqueness.4-optimal-weighted-networks/README.md](../../../answers/packages/vaniersel2009-uniqueness.4-optimal-weighted-networks/README.md).

## Executable checks

- [answers/packages/vaniersel2009-uniqueness.3-outgroup-types/verify.py](../../../answers/packages/vaniersel2009-uniqueness.3-outgroup-types/verify.py) returned success. Passed two base cases, 4096 four-taxon unit inputs and 72 weighted inputs.

Source-page evidence for this comparison: approximate character match 97.26%; page needs confirmation. Physical PDF page(s): 24.
