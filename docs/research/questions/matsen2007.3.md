# Quantify exact mimicry and incorrect Euclidean reconstruction

`matsen2007.3` · Final section (before the Acknowledgements), p. 771. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-algebraic/matsen2007/paper.pdf#page=5) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-algebraic/matsen2007/questions.toml#L36)

How often does mixed branch repulsion occur when the branch lengths are chosen at random?

A draft on GitHub shows that exact cross-topology mimicry has probability zero under a full-dimensional continuous law on branch lengths. For a specified alternating mixture it computes the exact conditional probability of selecting the wrong Euclidean tree. Under independent uniform fidelities and mixing weight it gives the lower bound $4000^{-11}$. Other inference losses and branch-length laws remain open.

## Results and evidence

- **Probabilities of exact and inferred quartet repulsion under specified branch-length laws** (partial answer). Exact equality and strict Euclidean misclassification have distinct frequencies. A complete numerical frequency is obtained on a conditioned alternating prior and a lower bound on the independent full-dimensional prior. Other losses and laws remain. [Answer](../../../answers/answer--matsen2007.3-random-lengths.json) · [Scope record](../../../relationships/matsen2007.3--answer--matsen2007.3-random-lengths.json)

Proofs and source comparisons are in [matsen2007.3-random-lengths/README.md](../../../answers/packages/matsen2007.3-random-lengths/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 5.
