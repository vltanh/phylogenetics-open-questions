# Bound the total size of smaller components in BuildNT and PPSS

`fernandezbaca2019.1` · Section 8 (Discussion), p. 22. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/fernandezbaca2019/paper.pdf#page=22) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/fernandezbaca2019/questions.toml#L4)

Is there a way to bound, asymptotically or in expectation, the total sizes of the smaller trees (components scanned for replacement edges) encountered during the execution of BuildNT and PPSS?

A draft on GitHub gives a sharp quadratic worst-case bound for both algorithms over the processing orders their specifications allow. Compatible binary profiles attain the bound for BuildNT; five-row matrices attain it for PPSS. The statistic counts component sizes. Expected sizes under a specified input law and the number of edges inspected by an implementation remain open.

## Results and evidence

- **Quadratic worst-case smaller-component totals in BuildNT and PPSS** (resolution). Sharp worst-case asymptotic over permitted orders for both specified algorithms. Distribution-specific expectations, particular implementations and the actual number of edge scans are outside this conclusion. [Answer](../../../answers/answer--fernandezbaca2019.1-quadratic-splits.json) · [Scope record](../../../relationships/fernandezbaca2019.1--answer--fernandezbaca2019.1-quadratic-splits.json)

Proofs and source comparisons are in [fernandezbaca2019.1-quadratic-splits/README.md](../../../answers/packages/fernandezbaca2019.1-quadratic-splits/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 22.
