# Quantify exact mimicry and incorrect Euclidean reconstruction

`matsen2007.3` · Final section (before the Acknowledgements), p. 771. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-algebraic/matsen2007/paper.pdf#page=5) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-algebraic/matsen2007/questions.toml#L36)

How often does mixed branch repulsion occur when the branch lengths are chosen at random?

Matsen and Steel distinguish exact mimicry in Proposition 6 from attraction to a different fitted topology in the discussion leading to the question. The question leaves the length law and fitting criterion unspecified.

## Probability statements

- For any joint density on the lengths of the binary symmetric quartet components, almost surely no mixing weight gives exact mimicry of a wrong topology.
- For uniform alternating pendant levels and a uniform common internal fidelity, all independent before forming the two swapped classes, strict Euclidean error has probability $1-\log 2$.
- With independent rate-two exponential lengths on all edges and independent uniform weight, strict Euclidean and likelihood error frequencies admit convergent rational enclosures. The explicit simultaneous wrong-fit region has probability above $1.412\cdot10^{-10}$. This only bounds the full probability from below.

The [manuscript](../../../answers/packages/matsen2007.3-random-lengths/docs/paper.pdf) proves the measure and model arguments. The [Lean proof map](../../../answers/packages/matsen2007.3-random-lengths/README.md) identifies the verified comparisons and hypotheses. [Draft resolution](../../../answers/answer--matsen2007.3-random-lengths.json) · [Scope](../../../relationships/matsen2007.3--answer--matsen2007.3-random-lengths.json)
