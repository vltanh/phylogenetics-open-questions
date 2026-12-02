# Calculate conditional phylogenetic-diversity moments at a target coverage

`nipperess2013.3` · Discussion, p. 571. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-placement/nipperess2013/paper.pdf#page=6) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-placement/nipperess2013/questions.toml#L36)

Extend the rarefaction formulae for PD to the coverage-based framework of Chao & Jost (2012).

Published work gives coverage-standardized rooted phylogenetic diversity for tip abundances. A draft on GitHub obtains exact conditional means and variances for rooted and unrooted marked trees at attainable interpolated Chao–Jost expected coverage, including coverage plateaus. Realized-coverage stopping and unconditional population sampling variance are separate questions.

## Results and evidence

- **Exact conditional rooted and unrooted PD moments on the Chao–Jost coverage axis** (resolution). Extends the source’s conditional rarefaction moments to Chao–Jost estimated expected coverage throughout the available interpolation range. Includes rooted and unrooted marked trees, including plateaus and mixed-size variance. Category labels are required to define coverage. Unknown population frequencies, realized-coverage stopping rules and unconditional sampling variance are different estimands. [Answer](../../../answers/answer--nipperess2013.3-coverage-moments.json) · [Scope record](../../../relationships/nipperess2013.3--answer--nipperess2013.3-coverage-moments.json)
- **Published coverage-based rarefaction for rooted phylogenetic diversity** (partial answer). Published coverage-standardized rooted PD for tip abundance. Interior and unrooted marks and exact conditional variances are addressed separately. [Answer](../../../answers/literature--nipperess2013.3-rooted-coverage.json) · [Scope record](../../../relationships/nipperess2013.3--literature--nipperess2013.3-rooted-coverage.json)

Proofs and source comparisons are in [nipperess2013.3-coverage-moments/README.md](../../../answers/packages/nipperess2013.3-coverage-moments/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 6.
