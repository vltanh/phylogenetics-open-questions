# Proof map

[Paper](paper.pdf) · [Challenge](../lean/palomar/ReticulationMoments/Challenge.lean) · [Solution](../lean/palomar/ReticulationMoments/Solution.lean) · [Comparator](../lean/palomar/ReticulationMoments/comparator.json)

The target namespace is `ReticulationMomentsChallenge`. The corresponding proofs live under `ReticulationMoments.Proof`.

| Manuscript | Target | Proof module |
| --- | --- | --- |
| Theorem 1. Equality of rectangular moments suffices. | `rectangular_moments_suffice` | [Inference](../lean/ReticulationMoments/Inference.lean) |
| Theorem 1. Recovery for normalized emissions. | `rectangular_moments_recover` | [Corollaries](../lean/ReticulationMoments/Corollaries.lean) |
| Corollary 2. Independent fresh draws at the means. | `fresh_draws_equal_means` | [Inference](../lean/ReticulationMoments/Inference.lean) |
| Theorem 6. Gaussian replacement for full-support product laws. | `gaussian_grid_exists` | [Grid](../lean/ReticulationMoments/Grid.lean) |
| Theorem 6. Positive atomic lower bound for full joint support. | `joint_atom_lower_bound` | [Corollaries](../lean/ReticulationMoments/Corollaries.lean) |
| Theorem 3. Two-site total variation. | `two_site_tv` | [Variation](../lean/ReticulationMoments/Variation.lean) |
| Theorem 7. Elimination of a single coordinate. | `eliminate_one` | [Bucket](../lean/ReticulationMoments/Bucket.lean) |
| Theorem 1. Inversion for arbitrary real tables with left inverses. | `recovery_by_inversion` | [Inference](../lean/ReticulationMoments/Inference.lean) |
| Theorem 6. Signed atomic lower bound for full joint support. | `signed_atom_lower_bound` | [Rank](../lean/ReticulationMoments/Rank.lean) |
| Theorem 6. Distinct positive Gaussian nodes. | `distinct_grid` | [Grid](../lean/ReticulationMoments/Grid.lean) |
| Theorem 6. Exact grid for arbitrary product priors. | `adaptive_grid` | [Optimal](../lean/ReticulationMoments/Optimal.lean) |
| Theorem 6. Minimality of the grid for signed replacements. | `grid_minimal` | [Optimal](../lean/ReticulationMoments/Optimal.lean) |
| Theorem 4. Variation bounded by count variation. | `count_bound` | [Loss](../lean/ReticulationMoments/Loss.lean) |
| Theorem 4. Attainment by revealing the switches. | `count_attained` | [Loss](../lean/ReticulationMoments/Loss.lean) |
| Theorem 8. Best-tree score inequalities. | `best_sandwich` | [Best](../lean/ReticulationMoments/Best.lean) |
| Theorem 5. Jukes–Cantor tree and transfer comparison. | `pair_comparison` | [Pair](../lean/ReticulationMoments/Pair.lean) |

## Correspondence

- `Defs` uses Borel probability measures on the real unit interval and a finite product cube. `Terms` expands each switch kernel in squarefree monomials and decodes them with a left inverse. `Rectangle` selects incident sites for each exponent. `Rules` proves both directions for linear sums of continuous functions, including expectation and atomic evaluation. The sufficiency and fresh-draw results do not require finite output alphabets. The left-inverse argument requires finite outputs and works without normalization.
- `Channel` and `Paths` express the likelihood as a mixture over assignments. `Loss` groups assignments by the counts of selected parents and uses nonnegativity and column sums for contraction. `Variation` integrates a quadratic polynomial. `PairDefs` and `Pair` sum over ancestral states with a uniform root and fixed Jukes–Cantor transitions. `Best` bounds the expected path maximum by comparing it to the individual path scores and their sum.
- `Gram` and `Spectral` diagonalize multiplication by the coordinate compressed to the polynomial space. `Gaussian` proves distinct nodes, positive weights and polynomial exactness. `Finite` handles a singular Gram form using an almost-everywhere vanishing polynomial and its finite root set. `Grid` treats full-support marginals. `Optimal` permits any factorizing moment law.
- `Rank` proves an injectivity test for evaluation at the proposed nodes. `Positive` obtains strict positivity of the square integral on a full-support cube. `Tensor` proves the corresponding result for a positive product grid by releasing coordinates one at a time. The dimension lower bounds apply to every finite observation formula on the cube, including dependent nodes with signed weights.
- `Bucket` reindexes the finite product by splitting off one coordinate. The supplied outside factor cannot depend on that coordinate. Empty scopes and unused coordinates are allowed.

## Boundaries

The matrix-rank hypothesis is expressed by a real left inverse. Independence is used through factorization of monomial moments. Count multiplicities in Lean are cardinalities of switch assignments. The paper evaluates these as products of binomial coefficients. Lean treats the Jukes–Cantor example by the explicit ancestral-state sum. Computing the block discrimination table, identifying the laws attaining the extrema of the best score, and the implementation and cost of repeated elimination are manuscript arguments. No result assumes an empirical fit.

The paper's single-coordinate replacement follows by factoring that coordinate out of each rectangular moment. The named fresh-draw target applies the identity simultaneously to independent single-use coordinates. The base and substitution model is the explicitly specified transfer example. Tree pruning on an arbitrary graph supplies the emission tables externally. The algebraic theorems make no inference about which network topologies realize arbitrary tables.

## Verification

`lake build` compiles all library modules and the separate Challenge and Solution. [Audit.lean](../lean/scripts/Audit.lean) checks the library and Solution declarations with `Lean.collectAxioms`, allowing `propext`, `Classical.choice` and `Quot.sound`. Its `.lake/route_deps.tsv` records proof dependencies for comparison with [the manuscript references](paper_routes.tsv). Comparator exports the Challenge and Solution separately and checks them with Lean, NanoDa and verified con-ron. The axiom audit excludes the Challenge placeholders.

[Exact checks](../checks/verify.py) use direct switching expansion and finite observations with known inverses. [Discrimination](../checks/discrimination.py) independently sums the transition products, enumerates the site-pair outcomes and computes longer-block count probabilities. The count law and grid lower bounds apply to mathematical expectations. Floating point quadrature needs a separate numerical error analysis.
