# When rate mixtures mislead distance and likelihood methods

For independent sites with a common law, a count recursion gives necessary and sufficient conditions for inconsistency of rules based on pattern counts and its prevalence under a specified parameter law. For every nonconstant finite mixture of nonnegative site rates in the symmetric model, a positive-length quartet region makes homogeneous maximum likelihood prefer a specific split even against general Markov fits on the other splits. The draft gives a sufficient radius, a DNA example and exact thresholds for the strict error probability of quartet distance methods under random assignment of pendant lengths.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/chang1996-inconsistency.1.json) · [Published comparisons](../chang1996-inconsistency.1/README.md)

## Reading the result

Theorem 1 uses a fixed rule for every count vector, including ties. Theorem 2 gives the strict error probability for random assignment of distinct pendant lengths. Theorem 3 gives a sufficient neighborhood where likelihood favors a specific quartet split, even against general Markov rivals on the same alphabet. Which split generated the data determines whether that choice is wrong.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later. The program uses fractions to evaluate the DNA example, sums the likelihood witness over hidden states and compares first and last error calculations with direct enumeration. The entries of `windows` in [results.json](results.json) give the probability of at least one tie or strict majority of ones, respectively, from length 3 through 10 for the indicated Bernoulli parameter. The distance margin compares products of Laplace transforms.

## Verification

[Windows](lean/MixtureRisk/Hits.lean) · [Thresholds](lean/MixtureRisk/Interval.lean) · [Least squares](lean/MixtureRisk/Projection.lean) · [Rival fits](lean/MixtureRisk/Bound.lean) · [Witness](lean/MixtureRisk/Separation.lean) · [Neighborhood](lean/MixtureRisk/Radius.lean) · [Eventual preference](lean/MixtureRisk/Failure.lean) · [Exact bounds](lean/MixtureRisk/Check.lean)

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The audit covers the library and [Solution](lean/palomar/MixtureRisk/Solution.lean). The independent [Challenge](lean/palomar/MixtureRisk/Challenge.lean) contains statement placeholders.

Lean proves the finite window optimization under visit identities and the tail test under the stated limits. It proves the distance exchange, thresholds and risk formula, the metric least squares comparisons, the star likelihood bound from a conditional factorization, a positive symmetric witness and eventual strict score dominance for convergent frequencies on the generating AB|CD split. It checks rational bounds for the DNA example. The paper supplies the sampling, prior integration and graphical arguments, other source splits and likelihood maximization including zeros.

## Proof map

| Declaration in `MixtureRiskChallenge` | Manuscript or source |
|---|---|
| `alphabet_pos` | Section 3, transition laws and overlap |
| `row_law` | Section 3, transition laws and overlap |
| `row_pos` | Section 3, transition laws and overlap |
| `factor_pos` | Section 3, transition laws and overlap |
| `overlap` | Section 3, transition laws and overlap |
| `cov_sum` | Sections 2 and 3, covariance and expectations |
| `positive_cov` | Sections 2 and 3, covariance and expectations |
| `centered` | Sections 2 and 3, covariance and expectations |
| `expand_star` | Sections 2 and 3, covariance and expectations |
| `rate_interval` | Section 2, strict covariance and tilted exchange |
| `rate_cov` | Section 2, strict covariance and tilted exchange |
| `pairing` | Section 2, strict covariance and tilted exchange |
| `strict_distance` | Section 2, transformed distances |
| `exchange` | Section 2, transformed distances |
| `continuous_distance` | Section 2, transformed distances |
| `sorting` | Theorem 2, sorting and risk thresholds |
| `thresholds` | Theorem 2, sorting and risk thresholds |
| `factorize` | Theorem 3, product and marginal bounds |
| `project` | Theorem 3, product and marginal bounds |
| `split_bound` | Theorem 3, product and marginal bounds |
| `gain` | Theorem 3, quadratic lower bound and strict gain |
| `improve` | Theorem 3, quadratic lower bound and strict gain |
| `transport` | Theorem 3, transfer of a score gap and eventual domination |
| `eventual_mass` | Theorem 3, transfer of a score gap and eventual domination |
| `lift_law` | Theorem 3, diagonal embedding and positive radius |
| `lift_score` | Theorem 3, diagonal embedding and positive radius |
| `lift_lower` | Theorem 3, diagonal embedding and positive radius |
| `cushion` | Theorem 3, diagonal embedding and positive radius |
| `positive_radius` | Theorem 3, diagonal embedding and positive radius |
| `smoothed` | Theorem 3, full support and retained mass |
| `diag_bound` | Theorem 3, full support and retained mass |
| `star_law` | Theorem 3, star law and marginals |
| `star_marginals` | Theorem 3, star law and marginals |
| `quartet_mass` | Theorem 3, quartet law and diagonal comparison |
| `diagonal_lower` | Theorem 3, quartet law and diagonal comparison |
| `expected_excess` | Theorem 3, mean excess ratio |
| `competitor` | Theorem 3, rival bound and improving witness |
| `candidate` | Theorem 3, rival bound and improving witness |
| `retain` | Theorem 3, witness margin and positive floor |
| `minimum` | Theorem 3, witness margin and positive floor |
| `neighborhood` | Theorem 3, coordinatewise neighborhood |
| `change_split` | Theorem 3, split identity and generating tree |
| `mixed_law` | Theorem 3, split identity and generating tree |
| `bounds` | Theorem 3, split identity and generating tree |
| `short_edges` | Theorem 3, split identity and generating tree |
| `failure` | Theorem 3, eventual score dominance for AB|CD |
| `boundary` | Section 2, sign criterion and strict decrease |
| `falling` | Section 2, sign criterion and strict decrease |
| `mixture_region` | Section 3, robustness of a uniform likelihood gap |
| `model_inclusion` | Section 5, nested fitted models |
| `project_metric` | Section 2, least squares projection and residual comparison |
| `contrast_bound` | Section 2, least squares projection and residual comparison |
| `residual_gap` | Section 2, least squares projection and residual comparison |
| `packing` | Theorem 1, optimization and monotone limit criterion |
| `tail_test` | Theorem 1, optimization and monotone limit criterion |
| `first_last` | Theorem 1, first and last visit formulas and finite averaging |
| `integrated` | Theorem 1, first and last visit formulas and finite averaging |
| `numerical_mean` | Section 4, rational moments and score certificate |
| `second_moment` | Section 4, rational moments and score certificate |
| `numerical_bounds` | Section 4, rational moments and score certificate |
| `certificate` | Section 4, rational moments and score certificate |
