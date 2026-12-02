# Construct unrooted MDC anomalies on every six- to eight-taxon shape

`alanzi2021.1` · Discussion, p. 10. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/alanzi2021/paper.pdf#page=10) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/alanzi2021/questions.toml#L4)

Give a general proof that the unrooted MDC criterion (UMDC) is inconsistent for species trees with 6 to 8 taxa, by showing that every such tree has branch lengths making it mimic the five-taxon caterpillar or balanced tree.

A draft on GitHub constructs positive finite species-tree branch lengths on every rooted binary shape with at least six leaves for which an incorrect tree has strictly smaller expected unrooted deep-coalescence cost. This covers every six-, seven- and eight-taxon shape in the question. Independent loci then give eventual almost-sure exclusion of the true tree.

## Results and evidence

- **Unrooted MDC fails on every binary species-tree shape with at least six taxa** (resolution). Alanzi and Degnan (2021, Discussion, p. 10) ask for finite positive MSC lengths on every six- through eight-taxon rooted binary species shape. The draft answers/packages/alanzi2017.1-umdc-all-shapes, Theorems 2 and 3, Proposition 4, Theorems 7 and 10, and the final Application construct five pendant blocks on every shape with at least six tips. Their exact minimum-over-rootings identity, positive quintet gap and isolation-stem bound yield a strict expected advantage for a wrong root and eventual almost-sure exclusion of the true tree under independent loci. This is a project manuscript claim. The package reports an uncompiled Lean draft. https://doi.org/10.1371/journal.pone.0251107 and https://github.com/vltanh/phylogenetics-open-questions/pull/248 [Answer](../../../answers/answer--alanzi2017.1-umdc-all-shapes.json) · [Scope record](../../../relationships/alanzi2021.1--answer--alanzi2017.1-umdc-all-shapes.json)

Proofs and source comparisons are in [alanzi2017.1-umdc-all-shapes/README.md](../../../answers/packages/alanzi2017.1-umdc-all-shapes/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 10.
