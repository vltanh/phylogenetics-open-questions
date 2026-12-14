# The processor exponent in parametric module allocation

[Question `bodlaender2000.1`](../../../questions/bodlaender2000.1.json) · [Source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/bodlaender2000/questions.toml#L4)

[Section 3.5, pp. 175–176](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/bodlaender2000/paper.pdf#page=9) defines a graph of bounded pathwidth with unary execution costs and pairwise communication or interference costs. [Section 5, p. 186](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/bodlaender2000/paper.pdf#page=20) asks about processor dependence in the exponent for the parametric version. The [parametric allocation paper](https://doi.org/10.1109/12.277293) asks for optimal assignments as a common parameter varies.

The [draft](../../../answers/packages/bodlaender2000.1-parametric-output/docs/paper.pdf) bounds the arithmetic work for the affine pieces and assignment pointers by $f(p,k,\varepsilon)m^{1+\varepsilon}$. Printing all assignments adds $O(mL)$ for $L$ pieces. Theorem 1 applies at pathwidth $k$. Section 6 gives the growing processor lower bound on paths and the lattice upper bound on supplied tree decompositions. The [verification map](../../../answers/packages/bodlaender2000.1-parametric-output/README.md#verification) separates the Lean statements from the manuscript arguments.

[Answer](../../../answers/answer--bodlaender2000.1-parametric-output.json) · [Scope](../../../relationships/bodlaender2000.1--answer--bodlaender2000.1-parametric-output.json)
