# Reconcile a prescribed gene root with an unknown species root

`brejova2017.2` · Conclusions, p. 15. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/brejova2017/paper.pdf#page=15) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-species-tree/brejova2017/questions.toml#L11)

Solve isometric reconciliation of a rooted gene tree with an unrooted species tree.

A draft on GitHub finds all species-root positions and their reconciliation witnesses when the gene root is supplied. Fixing the scale at one recovers the isometric model, including roots in the interior of edges and an allowed stem above the species root.

## Results and evidence

- **Scaled isometric reconciliation with unknown roots** (resolution). Fix the supplied gene root, leave the species root free, and use scale one. The full root locus and witnesses solve this input model. See answers/packages/brejova2017.2-source-comparisons/README.md. [Answer](../../../answers/answer--brejova2017.4-scaled-rooting.json) · [Scope record](../../../relationships/brejova2017.2--answer--brejova2017.4-scaled-rooting.json)

Proofs and source comparisons are in [brejova2017.2-source-comparisons/README.md](../../../answers/packages/brejova2017.2-source-comparisons/README.md), [brejova2017.4-scaled-rooting/README.md](../../../answers/packages/brejova2017.4-scaled-rooting/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 15.
