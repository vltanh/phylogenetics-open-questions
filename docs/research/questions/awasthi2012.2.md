# Rule out exact reconstruction at squared-logarithmic excess under ETH

`awasthi2012.2` · Section 5 (Discussion and Open Problems), p. 35. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/awasthi2012/paper.pdf#page=11) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/awasthi2012/questions.toml#L11)

Design exact algorithms for near-perfect phylogeny that are efficient even when $q = \omega(\log d)$; the authors suspect that even $q = O((\log d)^2)$ poses quite a challenge.

A draft on GitHub reduces sparse satisfiability to exact reconstruction with optimum excess $q=\Theta((\log d)^2)$ on varying binary coordinates. A polynomial-time exact solver throughout this range would contradict the Exponential Time Hypothesis. The randomized conclusion uses randomized ETH. The hard instances have an observed taxon within Hamming distance two of every taxon.

## Results and evidence

- **An ETH barrier at every testable superlogarithmic excess bound** (resolution). Conditionally rules out polynomial exact reconstruction on the squared-logarithmic promise singled out in §5 and on every efficiently testable superlogarithmic upper envelope. ETH or randomized ETH is explicit for the respective computational model. [Answer](../../../answers/answer--awasthi2012.2-superlogarithmic-excess.json) · [Scope record](../../../relationships/awasthi2012.2--answer--awasthi2012.2-superlogarithmic-excess.json)

Proofs and source comparisons are in [awasthi2012.2-superlogarithmic-excess/README.md](../../../answers/packages/awasthi2012.2-superlogarithmic-excess/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 11.
