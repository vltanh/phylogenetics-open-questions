# Exact coefficient formulas and limit laws for Rogers’ index

The [manuscript](docs/paper.pdf) gives the mean and variance of Rogers’ index
and stairs1 under Yule and uniform labelled sampling. The coefficient
formulas compute all sizes through $N$ with a constant number of
degree-$N$ polynomial products. The limiting mean fractions are
$2-2\log 2$ and $2-4/\pi$. The manuscript proves that the centered
statistics have nondegenerate Gaussian limits.

In the [reference implementation](algorithm/moments.py), call
`tables(N, "Yule")` or `tables(N, "PDA")` for pairs of exact means and
variances indexed by leaf count. For stairs1 and $n\ge2$, divide the two
moments by $n-1$ and $(n-1)^2$ respectively. Both singleton
moments are zero.

Run `lake build` in `lean/`. The [Lean targets](lean/palomar/Rogers/comparator.json)
cover both models’ exact coefficient formulas, stairs1 normalization, finite
variance bounds, separation at two thirds, and the variance and error
consequences of the moment limits. The manuscript uses the published
fringe-tree theorems for the moment limits and Gaussian laws.

The [standalone archive](submission.zip) contains the manuscript, reference
implementation and Lean package. Verify it with
`sha256sum -c submission.sha256`.
