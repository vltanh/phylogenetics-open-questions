# Improve the arithmetic bound for isometric reconciliation

`brejova2017.1` · Extensions of the problem, 'Unrooted input trees', p. 12; Conclusions, p. 15. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/brejova2017/paper.pdf#page=15) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/brejova2017/questions.toml#L4)

Find a faster algorithm for isometric reconciliation when both the gene tree and the species tree are unrooted (the given one runs in $O(N^5 \log N)$), perhaps by proving a better upper bound on the number of intervals that must be considered as possible root locations.

A draft on GitHub gives an $O(N^3)$ arithmetic algorithm with both roots free and the scale fixed at one, improving the source’s $O(N^5\log N)$ bound. The algorithm searches root positions at internal vertices and in edge interiors and returns reconciliation witnesses.

## Results and evidence

- **Scaled isometric reconciliation with unknown roots** (resolution). Set scale one and leave both roots free. The $O(N^3)$ arithmetic root-chart algorithm improves the requested $O(N^5 \log N)$ bound. See answers/packages/brejova2017.2-source-comparisons/README.md. [Answer](../../../answers/answer--brejova2017.4-scaled-rooting.json) · [Scope record](../../../relationships/brejova2017.1--answer--brejova2017.4-scaled-rooting.json)

Proofs and source comparisons are in [brejova2017.2-source-comparisons/README.md](../../../answers/packages/brejova2017.2-source-comparisons/README.md), [brejova2017.4-scaled-rooting/README.md](../../../answers/packages/brejova2017.4-scaled-rooting/README.md).

Source-page evidence for this comparison: full normalized quotation; unique page location. Physical PDF page(s): 15.
