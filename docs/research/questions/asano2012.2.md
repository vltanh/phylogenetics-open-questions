# Compare two fixed-level networks in deterministic linear time

`asano2012.2` · Section 7 (Final remarks), second open problem, p. 89. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/paper.pdf#page=13) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/questions.toml#L11)

How quickly can the Robinson–Foulds distance between two level-$k$ phylogenetic networks with $k > 1$ be computed, faster than $O(ne)$ by exploiting the compact interval-list representation of Lemma 6 (perhaps by hashing)?

A draft on GitHub gives a deterministic linear-time algorithm at each fixed network level. Power sums in the first leaf order identify its interval clusters even when the second network has a different leaf order. Multiplicities are retained. The earlier randomized rectangle-count method has a certified retry bound; the deterministic graph algorithm uses Asano et al.’s interval preprocessing theorem.

## Results and evidence

- **Exact deterministic comparison of level-k hardwired cluster multisets** (resolution). Both inputs may have level above one and unrelated compact leaf orders. The bound holds for each fixed level k, using Theorem 4 of the source for native interval preprocessing. The multiplicity and half-distance conventions agree. [Answer](../../../answers/answer--asano2012.2-deterministic-runs.json) · [Scope record](../../../relationships/asano2012.2--answer--asano2012.2-deterministic-runs.json)

Proofs and source comparisons are in [asano2012.2-deterministic-runs/README.md](../../../answers/packages/asano2012.2-deterministic-runs/README.md).

## Executable checks

- [answers/packages/asano2012.2-deterministic-runs/check.py](../../../answers/packages/asano2012.2-deterministic-runs/check.py) returned success. 150634 cross-order signatures, 1500 network pairs passed

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 13.
