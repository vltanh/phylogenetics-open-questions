# Proof map

[Article](paper.pdf) · [Manuscript](paper.tex) · [Declaration table](theorem-map.tsv) · [Proof references](paper_routes.tsv) · [Scope](REPORT.md)

The [declaration table](theorem-map.tsv) pairs each Comparator target with the library proof and manuscript statement. The [statement interface](../lean/ExactCycleTest/Statements.lean) imports probability and statistic definitions independently of the proofs. [Defs](../lean/ExactCycleTest/Defs.lean) uses indices `0,1,2` for resolutions, `0,1,2,3` for survival parameters and real arithmetic. [Model](../lean/ExactCycleTest/Model.lean) represents a count row by the first two counts. [Statistic](../lean/ExactCycleTest/Statistic.lean) gives the branch ratios, log profiles and exponential tilt.

## Geometry and probability

| Paper | Library | Key argument |
| --- | --- | --- |
| `prop:image` | [Geometry](../lean/ExactCycleTest/Geometry.lean) | `three_cycle_image` constructs the inverse with a positive margin below the bound on the internal factor. `star_attained` evaluates the inverse at the crossing. |
| `lem:grid` | [Grid](../lean/ExactCycleTest/Grid.lean), [Power](../lean/ExactCycleTest/Power.lean) | The sigma grid enumerates count triples with total n. The mass expansion applies the binomial theorem twice. The grid cardinality follows by Pascal's recurrence. |
| `lem:fit` | [Saturated](../lean/ExactCycleTest/Saturated.lean), [Projection](../lean/ExactCycleTest/Projection.lean), [Search](../lean/ExactCycleTest/Search.lean), [Score](../lean/ExactCycleTest/Score.lean) | Bound the monomials by exponentials. `dual_witness` constructs a single vector valid on the whole branch and handles zero fitted coordinates. `ratio_lrt` attains the constrained maximum and dominates every null likelihood ratio. |
| `prop:dense` | [Geometry](../lean/ExactCycleTest/Geometry.lean), [Dense](../lean/ExactCycleTest/Dense.lean) | `four_cycle_inverse` gives positive parameters for a strict minimum in coordinate two. `four_dense_bound` permutes coordinates and mixes towards a point on the anomalous arm. A randomized count test has continuous rejection probability. |

## Calibration and decisions

| Paper | Library | Key argument |
| --- | --- | --- |
| `thm:test` | [Grid](../lean/ExactCycleTest/Grid.lean), [Tail](../lean/ExactCycleTest/Tail.lean), [Bernstein](../lean/ExactCycleTest/Bernstein.lean) | Reindex rows by a resolution permutation. The factorial identity preserves multiplicity and a product permutation preserves the score. `tail_polynomial` factors each row into binomial weights. |
| `thm:test` | [Finite](../lean/ExactCycleTest/Finite.lean), [Calibration](../lean/ExactCycleTest/Calibration.lean), [Decisions](../lean/ExactCycleTest/Decisions.lean) | `finite_composite_size` takes a largest rejected score. `pValue_attained` realizes the supremum. `composite_size` and `exact_size` construct the grid law and apply the finite lemma. `sharp_threshold` uses a maximizing null. |
| `thm:fast` | [Search](../lean/ExactCycleTest/Search.lean), [Finite](../lean/ExactCycleTest/Finite.lean), [Score](../lean/ExactCycleTest/Score.lean) | `branch_duality` bounds all rows using the witness from a middle row. Exponents add exactly at a midpoint, giving `row_concavity` and ordered log differences. `strict_row_interval` uses `sublevel_no_gap`. `ratio_accept` makes the complement a union. |
| `thm:bound` | [Bernstein](../lean/ExactCycleTest/Bernstein.lean), [Restrict](../lean/ExactCycleTest/Restrict.lean), [Calibration](../lean/ExactCycleTest/Calibration.lean) | Pascal recursion and affinity give restriction, endpoints, adjacent differences and width. `certified_upper` bounds the maximum from an interval cover. |
| `thm:decision` | [Decisions](../lean/ExactCycleTest/Decisions.lean), [Coverage](../lean/ExactCycleTest/Coverage.lean) | `square_bound` checks the sign implication given a factorization and nonnegative controls. `strict_cover` proves a uniform width guarantee for any strictly positive Bernstein polynomial. |
| `thm:family` | [Decisions](../lean/ExactCycleTest/Decisions.lean) | `screening_size` takes any finite joint law whose pushforwards give the specified multinomial marginals. The screen may use the whole sample. The index set consists of true nulls. |
| `thm:robust` | [Decisions](../lean/ExactCycleTest/Decisions.lean) | `balanced_ratio` proves the branch comparison between mirror positions for the first axis. `tail_monotone` orders the calibrated p-values. `robust_screen` uses any replacement rows dominating the latent ratios outside an exceptional event. |

## Power

| Paper | Library | Key argument |
| --- | --- | --- |
| `lem:distance` | [Distance](../lean/ExactCycleTest/Distance.lean) | Clamping minimizes the absolute deviation on the distinguished coordinate. A two-variable absolute-value identity handles its companions. `distance_minimizer` attains the global minimum. |
| `lem:decay` | [Exponential](../lean/ExactCycleTest/Exponential.lean), [Tilt](../lean/ExactCycleTest/Tilt.lean), [Power](../lean/ExactCycleTest/Power.lean) | `binary_exp` bounds the derivative of the log moment generating function. The tilted law has total at most one. A witnessing subset gives `pointwise_decay`, and summing over nonempty proper subsets gives `concentration`. |
| `thm:power` | [Power](../lean/ExactCycleTest/Power.lean) | Bound each null mass by the observed likelihood ratio on its inclusive tail. Apply exponential decay at the nearest null distance. `finite_power` uses concentration at half the population distance. |
| `thm:perturb` | [Power](../lean/ExactCycleTest/Power.lean) | `robust_power` bounds the rejection probability when the replacement and latent empirical vectors are close outside an exceptional event. The paper derives the normalized distance bound from the substitution budget. |
