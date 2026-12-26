# Correlated indel rates in protein trees from ordered stretch reports

A hidden rate class persists or is redrawn along an ordered record of substitution columns and binary stretch patterns. A forward recursion sums the rate history on each protein tree, retaining both constant signs at substitution sites. For at most $K$ classes, positive persistence and positive variance of pair discordance probabilities, the unannotated population law of $2K-1$ consecutive pair indicators identifies persistence, the normalized rate law and the path time. The length is sharp for this statistic.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/kishino1990.1.json) · [Related likelihoods](../kishino1990.1-heterogeneous-indels/README.md)

## What is observed

Supply the order of amino acid columns and variable stretch patterns. At an amino acid column, both constant binary patterns contribute to the likelihood. A stretch supplies one binary pattern even if it spans many residues. Annotation multipliers can alter the indel rate by position. The likelihood conditions on the opportunities and supplied covariates.

## Verification

[Definitions](lean/StretchRates/Defs.lean) · [Binary emissions](lean/StretchRates/Emissions.lean) · [Observable tests](lean/StretchRates/Main.lean) · [Identification](lean/StretchRates/Identify.lean) · [Sharpness](lean/StretchRates/Sharp.lean)

The [annotated likelihood](lean/StretchRates/Exposure.lean) sums to one for any supplied annotation sequence and normalized conditional emissions. The identification bound concerns the population law without annotations. The [GeoPIP calculation](lean/StretchRates/Marginal.lean) uses segment probabilities as inputs. The paper describes the tree interpretation of the finite kernels, the distance reconstruction, the enumeration of invisible segments and the cost of the recurrences.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/StretchRates/Solution.lean). The independent [Challenge](lean/palomar/StretchRates/Challenge.lean) contains statement placeholders.

Run `python3 -B check.py` with Python 3.10 or later. The [script](check.py) enumerates latent paths on a quartet, verifies annotated word probabilities, recovers moments, compares short binary words and checks the segmentation formulas with synthetic segment laws using exact fractions.

## Proof map

| Declaration in `StretchRatesChallenge` | Manuscript or source |
|---|---|
| `report_law` | Sections 1 and 3, report and branch probabilities |
| `report_test` | Sections 1 and 3, report and branch probabilities |
| `binary_law` | Sections 1 and 3, report and branch probabilities |
| `series` | Sections 1 and 3, report and branch probabilities |
| `pair_rate` | Sections 1 and 3, report and branch probabilities |
| `invert` | Sections 1 and 3, report and branch probabilities |
| `switch_law` | Section 2, latent paths and forward update |
| `push` | Section 2, latent paths and forward update |
| `forward_exact` | Section 2, latent paths and forward update |
| `match_model` | Section 2, latent paths and forward update |
| `normalized` | Theorem 1, likelihood and attainment |
| `maximum` | Theorem 1, likelihood and attainment |
| `mixture` | Sections 1 and 2, pruning operations and product tests |
| `branches` | Sections 1 and 2, pruning operations and product tests |
| `projection` | Sections 1 and 2, pruning operations and product tests |
| `repeat_two` | Theorem 2, lag and adjacent covariances |
| `skip_one` | Theorem 2, lag and adjacent covariances |
| `recover` | Theorem 2, lag and adjacent covariances |
| `recover_moments` | Theorem 2, triangular inversion |
| `all_atoms` | Theorem 2, isolation by polynomials |
| `identify` | Theorem 2, identification and scale |
| `scaled` | Theorem 2, identification and scale |
| `words` | Theorem 3, short words and interpolation |
| `signed` | Theorem 3, short words and interpolation |
| `pair_sign` | Theorem 3, positive weights and normalized rates |
| `realize` | Theorem 3, positive weights and normalized rates |
| `indistinguishable` | Theorem 3, positive weights and normalized rates |
| `factorization` | Section 5, maximum from GeoPIP equation (3) |
| `segmentation` | Section 5, maximum from GeoPIP equation (3) |
| `labels` | Theorem 4, independent labels and empty gaps |
| `invisible` | Theorem 4, independent labels and empty gaps |
| `no_columns` | Theorem 4, independent labels and empty gaps |
| `marginal_dp` | Theorem 4, marginal recurrence |
| `exposure` | Section 2, conditional likelihood with supplied annotations |
