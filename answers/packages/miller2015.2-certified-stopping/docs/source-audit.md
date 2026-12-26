# Source and novelty audit

Audit conducted 29–30 November 2026. The catalogue snapshot is
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. Negative search results are bounded evidence,
not proof of publication priority or completeness.

## Question and repository history

The catalogue places `miller2015.2` in **Statistical inference and optimization in tree spaces**,
marks it theoretical, and points to Section 2.2, Remark 2.6, journal page 63 of Miller,
Owen and Provan. The authors ask for a statistical assessment of the error to the exact
mean when an inductive-mean algorithm uses its minimum-iteration and stable-window parameters.
In the source, the mean being computed is that of the supplied finite collection of trees.

The parent audit read all 286 available open and closed PR records, fetched all 307 remote
branch heads without blobs, and scanned each head's top-level question directories. It also
read the main-branch catalogue, draft list, README, reference package, and related geometry
PR bodies. No earlier `miller2015.2` directory or substantive attempt was found. Known
`miller2015.1` work ([PR 281](https://github.com/vltanh/phylogenetics-open-questions/pull/281))
and `miller2015.6` work ([PR 147](https://github.com/vltanh/phylogenetics-open-questions/pull/147))
were excluded. See the accompanying [full-family selection audit](selection-audit.md).

## Primary literature read

| Source | Locator checked | Consequence for this package |
| --- | --- | --- |
| Miller, Owen and Provan, *Polyhedral Computational Geometry for Averaging Metric Phylogenetic Trees*, 2015, [DOI](https://doi.org/10.1016/j.aam.2015.04.002), [preprint](https://arxiv.org/pdf/1211.7046) | Algorithm 2.5 and Remark 2.6; preprint pages 12–13 | Supplies the actual finite-input resampling recursion and stopping question. The paper's `m` denotes input support indices; `k` denotes iteration count, leaving the source's `K,N,epsilon` for its stopping parameters. |
| Brunel and Serres, *Concentration of empirical barycenters in metric spaces*, ALT 2024, PMLR 237, 337–361, [paper](https://proceedings.mlr.press/v237/brunel24a/brunel24a.pdf), [publisher record](https://proceedings.mlr.press/v237/brunel24a.html) | Section 3.3, stochastic finite-data barycenter computation | Already supplies fixed-budget PAC guarantees. Those guarantees are explicitly credited in the draft and must be stated as prior work in the PR. |
| Brunel and Serres, *Finite sample bounds for barycenter estimation in geodesic spaces*, [arXiv:2502.14069v3](https://arxiv.org/abs/2502.14069v3) | Full PDF, especially the finite-data algorithms | Later finite-sample bounds are related prior work. The retrieved 38-page PDF's first-page arXiv imprint explicitly reads version 3, 6 July 2026; this date was rechecked directly on 30 November. No matching realized-path two-statistic certificate was found. |
| Sturm, *Probability measures on metric spaces of nonpositive curvature*, 2003, [DOI](https://doi.org/10.1090/conm/338/06080) | Variance inequality and convergence of inductive means | Classical foundation. The finite variance inequality is reproved from CAT(0) convexity in the draft. Almost-sure convergence is cited, not newly formalized. |
| Berg and Nikolaev, *Quasilinearization and curvature of Aleksandrov spaces*, 2008, [DOI](https://doi.org/10.1007/s10711-008-9243-3) | Quadrilateral/quasilinear Cauchy–Schwarz inequality | Classical four-point inequality used as a geometric hypothesis. The coupling summation and sharp certificate are derived explicitly. |
| Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, 2001, [DOI](https://doi.org/10.1006/aama.2001.0759) | CAT(0) geometry and four-leaf tripod factor | Supplies the standard BHV realization; the project does not claim a new formal construction of tree space. |

The exact statement of the source question is not a request to estimate an unknown population
mean from new data. Confusing that target with the finite collection's numerical mean would
overstate the result. Conversely, no unadjusted fixed-budget probability guarantee is claimed
to become valid at arbitrary stopping: our assertion is a deterministic finite-path inequality.

## Targeted novelty searches

In addition to reading the source and later primary papers, the audit searched combinations of
`inductive mean` with `a posteriori`, `barycenter` with `certificate`, `Fréchet mean` with
`a posteriori` and `CAT`, `Hadamard` with `quadratic minorant`, and `Sturm algorithm` with
`stopping bound mean trees`. The searches found concentration and asymptotic results, but no
matching sharp bound jointly using the accumulated quadratic credit and a finite transport
cost. The new claim is limited to that certificate, its all-pair sharpness, and the explicit
inspection procedure. The underlying CAT(0) inequalities, finite transport weak duality,
scalar quadratic solution, and laws of large numbers are credited foundations.

The broader original request for an optimal probability statement expressed solely in the
window parameters `K,N,epsilon` is not claimed to be solved. The certificate can be computed
at that rule's output, or used as an additional accuracy acceptance rule, with no independence
or probability calibration. It eventually accepts each positive tolerance under the source's
iid finite-input sampling, by the stated classical convergence results.

## Review and remaining uncertainty

No source author was contacted and no human endorsement is recorded. Mathematical and
source-level checks support the claimed result; they do not certify literature novelty.
The source pin and exact-check receipts are included so a reviewer can reproduce the local
package checks. Compilation and external Palomar processing remain unperformed.
