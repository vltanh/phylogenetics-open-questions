# Mean iteration counts for parametric alignment

`waterman1992.1` · [Waterman, Eggert and Lander, p. 6093](https://doi.org/10.1073/pnas.89.13.6090)

The [draft](../../../answers/packages/waterman1992.1-intersection-iterations/docs/paper.pdf) gives sharp worst-case bounds for the averages in the polygon cost formula. For words of length $n$, each average can grow as $\Theta(\log n)$. The vertex search starts afresh from the far-end optimum and the edge search from the continuation past the vertex. At a positive trial the product of the winning slope and residual contracts by a factor of four.

The lower bounds use separate word families over a fixed alphabet. In each, a positive fraction of the calls repeatedly halve the index of the trial competitor. The upper bound applies more generally to admissible starting competitors. The estimates do not specify the mean under a particular input law or a matching lower bound for methods that reuse previous queries.

[Scope](../../../relationships/waterman1992.1--answer--waterman1992.1-intersection-iterations.json) · [Lean targets, implementations and reproduction](../../../answers/packages/waterman1992.1-intersection-iterations/README.md)
