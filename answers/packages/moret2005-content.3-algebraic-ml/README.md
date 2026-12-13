# Exact fixed-tree likelihood with bounded parameter dimension

Draft partial answer to [moret2005-content.3](../../../questions/moret2005-content.3.json).
For compact semialgebraic likelihood models, fixed parameter dimension
and a fixed number of distinct site polynomials suffice for exact
optimization in time polynomial in the binary encoding of the counts
and polynomial input. An arbitrary number of tree edges can share
a fixed number of parameters. The exact score has a product-of-powers
representation.

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](docs/SOURCES.md)
- [Finite checker](checks/verify.py)
- [Lean statements](lean/palomar/AlgebraicML/Solution.lean)
- [Standalone pinned Palomar archive](submission.zip)

The checker covers exact examples of count compression, ties,
positive-dimensional stationary sets, rational logarithm bounds and
pruning. It does not implement general quantifier elimination or the
bound for linear forms in logarithms. The Lean draft states six
mathematical targets with unfinished proofs. Algorithmic bit complexity
and the logarithm-separation proof remain in the manuscript. Lean and
Comparator compilation were deferred.

Bernard M. E. Moret, Jijun Tang and Tandy Warnow posed the question.
The-Anh Vu-Le directed the research, and OpenAI Codex drafted the
proofs, checks, paper and Lean.
