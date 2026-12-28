# Gaussian and sequence tests of the three-point condition

**Partial result for mitchell2019.3.** For three taxa and iid aligned sites, an exact conditional test of the mismatch-distance three-point condition controls size uniformly through the star and is consistent against fixed alternatives. It applies to common strictly increasing distance corrections. Its tail envelope converges to the sharp $\chi^2_1$ calibration of the Gaussian minimum-gap test with known positive-definite covariance.

The Gaussian test uses known covariance. The conditional sequence test needs no covariance estimate and allows arbitrary dependence within an iid column. Linkage across sites, pair-specific corrections and general evolutionary distance estimators require separate analysis.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean verifies the geometric and finite-measure transfer steps, profile identities and confidence envelope. For sequence data it checks the null reduction, count-gap comparison, mixture algebra and discrete tail bound. Gaussian isoperimetry, the multinomial sampling law, asymptotic calibration and consistency are paper or cited inputs.

## Aligned sites

Count columns in which exactly one pair matches, ordered as AB, AC, BC. Constant and all-distinct sites make no contribution to the contrasts. A population mismatch probability is the probability of a nonconstant site minus the probability of the corresponding unique match. The null therefore requires the two smallest matching probabilities to coincide.

```sh
python checks/calibrate.py --counts 3 19 25
python checks/calibrate.py --sequences AACGT AACCT ATGAT
```

The program accepts aligned unambiguous DNA strings or nonnegative counts. It uses the squared gap between the smallest counts divided by their sum. An insufficient sum yields a p-value of one. For each possible number of observations forced to the largest-probability category, the remaining observations are uniform. The maximum inclusive tail over these strata is a valid rational p-value. The calculation uses quadratic arithmetic time in the retained count and linear storage in integers of increasing bit length.

## Gaussian experiment

Let `D ~ N₃(θ, Σ)` and let the null require the largest two components of `θ` to coincide. Write `s_jk² = Var(D_j − D_k)`. If `j` is an observed maximum, the exact twice-log-likelihood statistic is

`T(D) = min_{k ≠ j} (D_j − D_k)² / s_jk²`.

No inverse covariance matrix is needed to evaluate it. Its exact finite-parameter law is a sum of **three bivariate normal upper tails**, including at the star. For every known positive-definite covariance,

`sup_{θ in the null} Pθ(T > r²) = 2 Φ(−r)`.

Thus the χ²₁ upper tail is a **sharp uniform calibration** for this statistic. It can be conservative at a star; the star is not asserted to be least favorable. The proof applies to every closed Gaussian null whose complement consists of finitely many disjoint open convex cells. Gaussian isoperimetry is the credited classical input.

An optional Berger–Boos confidence-envelope algorithm uses one-dimensional nuisance grids with explicit shift and quadrature error bounds. It is an optional valid rule in the exact-special-function model, not a claim of uniformly greater power.

## Scope

- The covariance is that of the observed distance estimator, including its sample-size scaling.
- The common distance height may be any real number. Nonnegative physical ultrametric distances are a subset, so the uniform test is valid there; the statistic is not the likelihood ratio with the extra positivity constraint imposed.
- Known covariance and exact Gaussian observations are substantive assumptions.
- Standard Gaussian construction/whitening, Borell isoperimetry, separation, the Gaussian CDF calculation, Gaussian linear-image and total-variation laws, and bounded-convergence specialization are explicit background interfaces. They are not new axioms or disguised assumptions of the full conclusion.
## Reproduce

The default calculator uses only the Python standard library:

```bash
python checks/calibrate.py --data '[6,3,2]' --cov '[[1,0,0],[0,1,0],[0,0,1]]' --alpha 0.05
```

It returns `T = 9/2` and a rigorous rational interval around `0.033894853524689274`. The decision compares the rational upper endpoint with the chosen rational significance level.

For the optional adaptive prototype and all regression checks:

```bash
python -m pip install -r checks/requirements.txt
python checks/calibrate.py --adaptive
python checks/verify.py
python checks/check_sources.py
python checks/check_package.py
python checks/independent_profile.py
python checks/build_submission.py
```

The adaptive output explicitly says `floating_point_rounding_enclosed: false`. Its analytic bounds control gridding and quadrature; SciPy rounding is not enclosed. The default uniform calculator uses exact Fraction arithmetic, alternating-series bounds and integer square roots instead.

Local verification commands

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

See the [paper](docs/paper.pdf), [source](docs/paper.tex), [comparison configuration](SUBMISSION.md), [verification scope](checks/VERIFICATION.md) and [literature](SOURCES.md).
