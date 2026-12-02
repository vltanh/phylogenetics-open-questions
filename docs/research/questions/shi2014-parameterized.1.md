# Improve the rooted agreement-forest bound for multiple trees

`shi2014-parameterized.1` · Section 5 (Conclusion), p. 10. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/shi2014-parameterized/paper.pdf#page=10) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/shi2014-parameterized/questions.toml#L4)

Improve further the running time of the parameterized algorithms for the Maximum Agreement Forest problem on multiple binary phylogenetic trees ($O(3^k n)$ for rooted trees, $O(4^k n)$ for unrooted trees), which seems to require new observations and new algorithmic techniques.

Shi, Chen, Feng and Wang’s hard multifurcating algorithm specializes on $m$ rooted binary trees with $n$ labels to $O(2.42^{K-1}m^3n^4)$ time for forest order at most $K$. This improves the exponential base from three. The corresponding unrooted problem for arbitrarily many input trees remains open.

## Results and evidence

- **Published improvement of the rooted multiple-tree agreement-forest branching base** (partial answer). Improves the rooted exponential dependence for arbitrarily many binary input trees, with a larger polynomial factor. The unrooted arbitrary-m input target remains open. [Answer](../../../answers/answer--shi2014-parameterized.1-rooted-maf.json) · [Scope record](../../../relationships/shi2014-parameterized.1--answer--shi2014-parameterized.1-rooted-maf.json)

Proofs and source comparisons are in [shi2014-parameterized.1-rooted-maf/README.md](../../../answers/packages/shi2014-parameterized.1-rooted-maf/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 10.
