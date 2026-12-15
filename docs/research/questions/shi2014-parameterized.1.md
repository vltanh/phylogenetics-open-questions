# Computing agreement forests on multiple binary trees

`shi2014-parameterized.1` · Section 5 (Conclusion), p. 10. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/shi2014-parameterized/paper.pdf#page=10) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/shi2014-parameterized/questions.toml#L4)

Improve further the running time of the parameterized algorithms for the Maximum Agreement Forest problem on multiple binary phylogenetic trees ($O(3^k n)$ for rooted trees, $O(4^k n)$ for unrooted trees), which seems to require new observations and new algorithmic techniques.

## Published rooted result

Shi, Chen, Feng and Wang give a [hard multifurcation algorithm](https://doi.org/10.1016/j.jcss.2018.03.002). For $m$ connected rooted inputs on $n$ labels and order bound $K$, the excess budget is $K-1$. Their Theorem 5.1 gives $O(2.42^{K-1}m^3n^4)$. [Source comparison](../../../answers/packages/shi2014-parameterized.1-rooted-maf/README.md) · [Scope](../../../relationships/shi2014-parameterized.1--answer--shi2014-parameterized.1-rooted-maf.json)

## Joint cherry branching

A [draft](../../../answers/packages/shi2014-parameterized.1-joint-arms/docs/paper.pdf) groups leaves by their attachment along the same cherry path in every input. For total input size $N$, the resulting bounds are $O((1+\sqrt{2})^{K-1}N)$ rooted and $O(3^{K-1}N)$ unrooted. For disconnected inputs the common refinement of the component partitions gives a tighter starting budget. [Proof map and solvers](../../../answers/packages/shi2014-parameterized.1-joint-arms/README.md) · [Scope](../../../relationships/shi2014-parameterized.1--answer--shi2014-parameterized.1-joint-arms.json)
