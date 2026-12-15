# Global parsimony in the range of Fischer's Theorem 3

[Question](../../../questions/fischer2025-correctness.2.json) · [Discussion on p. 632](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/fischer2025-correctness/paper.pdf#page=18) · [Source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-gene-tree/fischer2025-correctness/questions.toml#L11)

For a binary tree $T$ on $n$ labelled leaves, take all binary characters of exact score $k>0$ on $T$. Fischer's Theorem 3 proves strict preference over NNI neighbors for $n>9k-11+\sqrt{9k^2-22k+17}$. Does this hold against every distinct binary competitor?

The [leaf-flip draft](../../../answers/packages/fischer2025-correctness.2-global-flips/docs/paper.pdf) gives an affirmative answer. Its recurrence bounds the total positive excess at score $k$ in terms of earlier layers. Equal score distributions bound the adverse part by the earlier positive excess. [Formal scope and tests](../../../answers/packages/fischer2025-correctness.2-global-flips/README.md) · [Claim](../../../relationships/fischer2025-correctness.2--answer--fischer2025-correctness.2-global-flips.json)

Fischer's [published comparison](../../../answers/literature--fischer2025-correctness.3-small-layers.json) covers scores one and two in this range. The [source notes](../../../answers/packages/fischer2025-correctness.3-global-scope/README.md) distinguish exact-score recovery from recovery using cumulative alignments and from identification by a set of characters. [Published scope](../../../relationships/fischer2025-correctness.2--literature--fischer2025-correctness.3-small-layers.json)
