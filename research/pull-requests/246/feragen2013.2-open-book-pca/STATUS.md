# Status: Partial

**Original question — `feragen2013.2` (2013).**

> Find the optimal geodesic segment PC1, the minimiser over pairs of endpoint trees of the sum of squared distances of the data to their projections onto the geodesic joining them (eq. 2).

Source: Feragen et al., *Tree-Space Statistics and Approximations for Large-Scale Analysis of Anatomical Trees*, Section 3.2, equation (2), p. 79, [DOI](https://doi.org/10.1007/978-3-642-38868-2_7). The original question concerns the paper's general tree space, not only a two-dimensional open book.

## Established scope

The package gives a globally complete finite algebraic algorithm in the full product `R × Spider_k`, for every finite `k ≥ 2` and arbitrary finite nonnegative weighted samples. Both endpoints are free. Explicit projection formulas, compactness, intercept elimination and degree-at-most-six stationary equations handle degeneracies and recover finite optimal endpoints.

The paper has ten numbered results, with 35 matching source-reviewed Lean targets. Lean has **not** been compiled or kernel-checked. Standard real-root arithmetic and the optional arrangement-pruning implementation lie outside the formal backend; an exhaustive-regime reference mode is provided.

## Remaining gap

General BHV and anatomical tree spaces have higher-dimensional and intersecting orthants whose geodesics need not stay in one pair plane. This algorithm does not cover those spaces. Even a BHV sample supported near a book chart is insufficient: no theorem here forces the ambient optimal segment to remain in that chart. An isometric-chart application requires the returned segment to be contained in the chart and establishes only chart-constrained optimality.

## Closure route and decision

No validated practical route to the full original problem is presently established. Finite semialgebraic encodings and quantifier elimination are potential general tools, but the full metric/endpoint encoding, complexity and originality would need separate proof; the present package does not supply them. Moving from one spine coordinate to another restricted local model would still leave the original question open.

The decision is to **pivot to an untouched question with a credible full endpoint**, rather than extend this special class incrementally. This result remains **Partial**.
