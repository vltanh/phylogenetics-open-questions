# Standard deviations for tree dimensions when the fitted tree changes

A draft gives standard deviations under a specified finite displacement law by refitting the rooted modified-likelihood forms, matching nodes by descendant sets and separating conditional variation from absence. A uniform signed displacement of $0.02$ on a uniformly chosen published tip coordinate gives root-time SD $0.02617$ under ordered starts and equation (2) ranking. A separate empirical bootstrap of the unrooted additive estimator gives central split SD $0.10103$ with zero on absence and $0.09515$ conditional on presence.

[Question](../../../questions/cavallisforza1967.13.json) · [Cavalli-Sforza and Edwards](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x) · [Source comparison](docs/sources.md) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## What the standard deviations describe

The [rooted refits](checks/rooted.json) use displacements on the fixed Cartesian axes of Table 3. They distinguish the length of the central edge of whichever tree wins from the length of a particular split, which can disappear. A conditional node coordinate is meaningful when that ancestral group occurs. Zero filling a position depends on the coordinate origin. The results include alternative starts and ranking conventions.

The [locus bootstrap](checks/results.json) resamples whole blood-group systems for an unrooted additive fit. The printed and corrected versions of the Fy chord give the same split frequencies. Neither law models the sampling of individuals.

## Reproduction

Use Python 3.10 or later with assertions enabled.

- `python3 -B checks/rooted.py` refits the forms at different decimal precisions and compares the output with the recorded [dimensions](checks/rooted.json).
- `python3 -B checks/rounding.py` checks the rational bounds on the likelihood comparison using Tables 3, 8 and 9.
- `python3 -B checks/verify.py` reproduces the additive bootstrap. `python3 -B checks/certificates.py` prints the witness lists used by [Inputs](lean/QuartetBootstrap/Inputs.lean).

From `lean/` run `lake build` followed by `lake env lean scripts/Audit.lean`. The audit checks the solution separately from the statement templates. The [comparator](lean/palomar/QuartetBootstrap/comparator.json) lists the public theorems. The [standalone archive](palomar-source.zip) includes these sources, the manuscript and the independent checks. Run `python3 checks/package.py --check` from the package root to check the archive and its [checksum](palomar-source.zip.sha256).

## Proof map

Lean proves the topology covariance decomposition, presence and rejection identities, rooted design and stage results, bounded stopping, tie selection and likelihood ratio inequality from the supplied enclosures. It verifies the additive optimization, exact split counts, unrestricted discrepancies and displayed additive SD bounds. The rooted iterations and their numerical SDs, mapping the source tables and forms, additive point estimates and table means are checked outside Lean.

[Fit](lean/QuartetBootstrap/Fit.lean) describes bounded iteration and candidate comparison. [Printed](lean/QuartetBootstrap/Printed.lean) supplies the arithmetic endpoints and [Defs](lean/QuartetBootstrap/Defs.lean) gives the quartet estimators and locus law. The public names below belong to `QuartetBootstrapChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `signed_fit` | [Ols](lean/QuartetBootstrap/Ols.lean) | Theorem 3, least squares, constraints and ties |
| `unique_signed_fit` | [Ols](lean/QuartetBootstrap/Ols.lean) | Theorem 3, least squares, constraints and ties |
| `nonnegative_fit` | [Ols](lean/QuartetBootstrap/Ols.lean) | Theorem 3, least squares, constraints and ties |
| `unique_optimal_fit` | [Ols](lean/QuartetBootstrap/Ols.lean) | Theorem 3, least squares, constraints and ties |
| `metric_optimal_splits` | [Ols](lean/QuartetBootstrap/Ols.lean) | Theorem 3, least squares, constraints and ties |
| `split_variance` | [Variance](lean/QuartetBootstrap/Variance.lean) | Proposition 4, variance and covariance of split lengths |
| `split_covariance` | [Variance](lean/QuartetBootstrap/Variance.lean) | Proposition 4, variance and covariance of split lengths |
| `topology_covariance` | [Variance](lean/QuartetBootstrap/Variance.lean) | Theorem 1, covariance across forms |
| `historical_counts` | [Enumeration](lean/QuartetBootstrap/Enumeration.lean) | Proposition 5, exact split weights and unrestricted discrepancies |
| `historical_unrestricted` | [Enumeration](lean/QuartetBootstrap/Enumeration.lean) | Proposition 5, exact split weights and unrestricted discrepancies |
| `historical_sd_bounds` | [Results](lean/QuartetBootstrap/Results.lean) | Proposition 5, standard deviations for the additive fit |
| `rooted_design_injective` | [Rooted](lean/QuartetBootstrap/Rooted.lean) | Theorem 2, rooted linear systems |
| `rooted_normal_equations` | [Rooted](lean/QuartetBootstrap/Rooted.lean) | Theorem 2, rooted linear systems |
| `first_accept` | [Choice](lean/QuartetBootstrap/Choice.lean) | Section 2, acceptance and comparison |
| `choice` | [Choice](lean/QuartetBootstrap/Choice.lean) | Section 2, acceptance and comparison |
| `successful_law` | [Choice](lean/QuartetBootstrap/Choice.lean) | Section 1, conditioning on acceptance |
| `optional_dimension` | [Choice](lean/QuartetBootstrap/Choice.lean) | Theorem 1, optional coordinate variance |
| `rounding_bound` | [Ratio](lean/QuartetBootstrap/Ratio.lean) | Section 3, likelihood bound from printed differences |
