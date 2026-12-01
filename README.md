# Universal decisiveness under stratified taxon sampling

Sanderson, McMahon and Steel ask how many randomly sampled loci suffice for their coverage pattern to distinguish every binary unrooted tree. The existing catalogue manuscript proves the homogeneous threshold. The new paper gives a sharp coefficient for finitely many taxon strata, including a stratum with sublinear population growth. Sampling is independent across every taxon and locus. The observable entries are exact induced trees, corresponding to q = 1. Universal recovery under arbitrary branch contraction and actual discordant gene trees remains outside the proved model. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [original question, p. 10](https://doi.org/10.1186/1471-2148-10-155) · [prior homogeneous result](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/drafts/sanderson2010.4-decisive-locus-threshold)

For each triple of classes, optimize a convex function on the seven possible row patterns of an uncovered triple. The function accounts for every possible overlap of two triples. Theorem 1 shows that the same leading coefficient works after any fixed number of locus erasures. In the example with a poorly sampled, sublinear class, all trees are distinguishable with high probability even though the expected number of uncovered triples diverges.

The source-coverage question has an earlier Claimed answer. This package contributes a new sharp heterogeneous-class extension. It gives the transition on either side of the coefficient. It leaves open the critical window for stratified sampling and universal recovery with partially resolved locus trees.

## Reproduction

Run `python3 checks/check.py` in the package directory. The checker enumerates coverage matrices, computes exact joint empirical-type probabilities, and tests the homogeneous rates and example exponents. In `checks/threshold.py`, `grid_threshold(classes, denominator)` evaluates a finite grid estimate for a list of (taxon sampling probability, class size exponent) pairs. It approximates the convex program; the floating-point output is not a certificate.

Build the PDF with `tectonic -X compile docs/paper.tex`. The six implementation proofs in the Lean draft are unfinished. Lean compilation, Comparator and kernel checks were deferred. [Source bridge](docs/AUDIT.md) · [Lean targets](lean/Strata/Results.lean) · [Palomar files](lean/palomar/Strata)
