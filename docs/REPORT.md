# Source and theorem audit

The catalogue lists Yule's final request on p. 63. Section IV pp. 51–53 gives his moment fitting procedure and p. 63 gives the sampling-error calculation. The catalogue row has no linked draft, progress evidence or follow-up paper. Searches of the repository, the all-state pull requests and the Yule questions found separate treatments of higher ranks, finite-age cutoffs and recovery after extinction. This package treats the statistical fit. [Original paper](https://doi.org/10.1098/rstb.1925.0002)

## Prior work

Yule cites Fisher when discussing the difficulty of a moment fit to the long tail. General likelihood efficiency and the one-step construction are classical. We use the finite-age primordial atom to establish strict information gain over the precise summaries chosen by Yule. [Fisher (1922)](https://doi.org/10.1098/rsta.1922.0009) · [Le Cam (1956)](https://doi.org/10.1525/9780520313880-014)

Garcia Garcia gives a likelihood algorithm for the one-parameter limiting Yule–Simon law. Reed and Hughes fit genus-size models with birth, death and observation assumptions of their own. Lambert derives exact age and size laws under precise branching and sampling conventions. The searches for finite-age two-parameter estimation, the singleton-and-mean fit and likelihood fitting found no prior proof of the strict efficiency comparison in this paper. [Garcia Garcia (2011)](https://doi.org/10.1016/j.amc.2011.03.092) · [Reed and Hughes (2002)](https://doi.org/10.1006/jtbi.2002.3009) · [Lambert (2025)](https://doi.org/10.1098/rstb.2023.0305)

## Statement mapping

| Manuscript | Draft declarations and scope |
| --- | --- |
| Theorem 1 | `mass_and_moments`, `prob_positive`, `jac_algebra`, `jac_positive`, `moment_range`. The last gives existence exactly on the open mean range and at most one solution everywhere for a given interior singleton fraction. |
| Theorem 2 | `score_gradient`, `affine_forces_coefficients`, `rank_from_tail`, `score_not_affine`, `residual_summable`, `information_strict`, `information_strict_model`, `strict_information_order`, `strict_covariance`. The matrix conclusions use the original time and specific/generic coordinates. |
| Theorem 3 | `one_step_both_coordinates`, `estimate_positive`, `linear_expansion`, `efficient_one_step`. The last two use sums over all ordered independent samples with their actual product probabilities. The characteristic function tests every real direction. |

The Lean natural-number index counts species beyond the first. The likelihood, scores, moments and explicit positive update are defined in the Challenge itself. Nine implementation targets contain direct proof holes. These are the differentiated tail expansion, mass and means, score derivatives, exact moment range, residual summability, both matrix orders, asymptotic linearity, and characteristic-function convergence. The other nine have draft proof scripts, some of which depend on those targets. The strict axiom audit retains its rejection of `sorryAx`. No Lean build, audit or comparator execution was requested in the draft stage.

## Computation

The table transcribes the genus counts by individual genus size in the four appendix tables on pp. 85–87. The checks recover 627 genera / 9,997 species, 1,024 / 5,719, 293 / 1,475 and 259 / 1,580. The published Table IV gives one fewer species for Cerambycinae. Both precision calculations use the same model at the four Table IV parameter pairs. The fitted values in the second table instead use the appendix frequencies.

The implementation integrates the continuous component on the log-geometric-probability scale using Gauss–Legendre quadrature. It computes the geometric tail bound used to truncate the per-genus Fisher series. The law has mass bounded by the geometric survival factor, the cutoff score grows at most linearly in size and the shape score is bounded. An independent calculation propagates raw moment influence vectors and checks both principal minors of the covariance difference. Repeated quadrature at orders 48 and 80, analytic moment identities and central finite differences give checks at the original four and three additional parameter settings. Both numerical scripts passed, and Tectonic rendered the manuscript.

Correlated group sampling, heterogeneous mutation ratios and finite-sample mean squared error require different analyses. The result here is pointwise first-order efficiency under the explicitly fitted sampling experiment.
