# Approximate all pairwise network distances with shared projections

`asano2012.4` · Section 7 (Final remarks), fourth open problem, p. 89. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/paper.pdf#page=13) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/questions.toml#L25)

Can the sublinear-time randomized approximation schemes for all-pairs Robinson–Foulds distances among large collections of trees (Pattengale et al. and others) be adapted to phylogenetic networks?

A draft on GitHub embeds twice the hardwired multiset Robinson–Foulds distance as a squared Euclidean distance, retaining every cluster occurrence. Random sign projections jointly approximate all pairs among $t$ networks within relative error $\varepsilon$ with failure probability at most $\delta$. After preprocessing, one pair takes $O(\varepsilon^{-2}\log(t/\delta))$ operations.

## Results and evidence

- **Simultaneous relative approximation of network RF after preprocessing** (resolution). All pairs of arbitrary rooted input networks; every vertex occurrence counts. Query time after shared preprocessing is independent of the network size; outputting the whole matrix takes at least quadratic time in the number of networks. [Answer](../../../answers/answer--asano2012.4-occurrence-sketch.json) · [Scope record](../../../relationships/asano2012.4--answer--asano2012.4-occurrence-sketch.json)

Proofs and source comparisons are in [asano2012.4-occurrence-sketch/README.md](../../../answers/packages/asano2012.4-occurrence-sketch/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 13.
