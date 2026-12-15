# Sequence length with rates across sites

`daskalakis2011.4` · Section 8 (Conclusion), p. 188. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/daskalakis2011/paper.pdf#page=40) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-statistics/daskalakis2011/questions.toml#L61)

Can the short-branch phylogeny reconstruction results, in particular the logarithmic sequence-length bounds, be extended to models in which a rate drawn independently at each site multiplies all edge lengths?

## Published bound

In the generalized Poisson model let branch lengths lie in $[f,g]$ with $0<f\le g$, and let the independent sitewise scalar rates have common mean-one law satisfying $\mathbb E e^{-M\Lambda}\le e^{-6g}$ for fixed $M$. For every fixed error tolerance, Mossel and Roch reconstruct the topology of sufficiently large trees in polynomial time from polynomially many sites. The logarithmic pilot in Proposition 6 gives a sparse set of paths for rate clustering. The tree reconstruction guarantee in Theorem 1 uses polynomial sequence length and the distortion condition of Assumption 1.

[Published answer](../../../answers/literature--daskalakis2006.2.json) · [Scope](../../../relationships/daskalakis2011.4--literature--daskalakis2006.2.json) · [Source comparison](../../../answers/packages/brejova2017.2-source-comparisons/README.md) · [Mossel and Roch](https://doi.org/10.1007/s00285-012-0571-4)

## An isolated slow rate

Let independent site multipliers have a common law with mass at least $p>0$ at $1$ and all other mass on $[1+\eta,\infty)$ for fixed $\eta>0$. With a supplied lower bound $p$, an independent pilot identifies disjoint short paths. Scoring test sites on these paths isolates the slow class without knowing $\eta$. For sufficiently large binary trees on the short-branch CFN or Jukes–Cantor grids at the slow rate, a polynomial-time estimator recovers the unrooted topology from $O(\log n+\log(1/\delta))$ sites with error at most $\delta$. The fast part can have unbounded support. At the slow rate, lengths lie on a fixed grid in $[f,g]$ with $f>0$ and $g<(\log 2)/4$ for CFN or $g<(\log 2)/8$ for Jukes–Cantor. A general rate distribution without an isolated component and the general reversible model remain open here.

[Draft and checks](../../../answers/packages/daskalakis2011.4-isolated-rate/README.md) · [Scope](../../../relationships/daskalakis2011.4--answer--daskalakis2011.4-isolated-rate.json) · [Lean statements](../../../answers/packages/daskalakis2011.4-isolated-rate/lean/palomar/SlowSites/Solution.lean)
