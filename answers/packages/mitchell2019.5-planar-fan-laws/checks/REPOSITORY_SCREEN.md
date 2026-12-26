# Selection and repository screen

Screen performed 29 November 2026 against main revision
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The family **Asymptotic inference near singularities and boundaries** contains
12 catalogue rows: ten theoretical and two experimental. Selection prioritized
the oldest available questions with a concrete proof route and a useful
algorithm or characterization.

## Repository searches

- Read the complete family rows in `questions.tsv`, the draft index and the
  Fischer reference layout. No selected question has a package on this main
  revision or an entry in the draft index.
- Retrieved all 286 open and closed pull requests available at screening time,
  and searched their titles and bodies for `steel2007-bayesian`, `mitchell2019`
  and `jaffe2026`, followed by topic searches.
- Listed 307 remote branch heads. Searched their names for the same source
  authors and for statistics, singularity, boundary, polytomy and star-paradox
  terms. Inspected the trees of the four broader statistics branches and the
  statistics research ledger. None contains the three selected question IDs.
- Found existing [PR #55](https://github.com/vltanh/phylogenetics-open-questions/pull/55),
  `mitchell2019.2-exact-topology-tests`, addressing the exact soft/hard topology
  tests. That question is excluded from this round, regardless of its catalogue
  row still being open. Related shrinking-edge work in
  [PR #216](https://github.com/vltanh/phylogenetics-open-questions/pull/216) was
  also excluded.

Searches find documented work; they cannot rule out unrecorded work or establish
publication priority. Each package separately records its primary-source
literature audit and the distinction between background and its new claims.

## Selection

| Question | Year | Decision |
| --- | ---: | --- |
| `steel2007-bayesian.1` | 2007 | Initially prioritized by age. Final primary-source check found Steel’s SC1 marked solved with credit to Susko (2008); retain the package as an explicit-form refinement and reproducible exposition, with novelty unconfirmed. |
| `steel2007-bayesian.2` | 2007 | Deferred: misspecification already has a substantial general literature; the precise non-clocklike extension needs its own novelty and model-scope audit. |
| `mitchell2019.1` | 2019 | Experimental/practice question; outside the requested theoretical selection. |
| `mitchell2019.2` | 2019 | Excluded: existing repository attempt, PR #55. |
| `mitchell2019.3` | 2019 | Selected: covariance-aware Gaussian ultrametric testing with an explicit statistic and calibration. |
| `mitchell2019.4` | 2019 | Experimental application question; outside this theoretical selection. |
| `mitchell2019.5` | 2019 | Selected: general planar fan distributions and a characterization of equal central laws. |
| `mitchell2019.6` | 2019 | Deferred: curved-model approximation needs quantitative approximation/error control beyond the selected linear-model work. |
| `jaffe2026.1` | 2026 | Deferred in favor of older questions; no resolution claimed. |
| `jaffe2026.2` | 2026 | Deferred in favor of older questions; no bootstrap guarantee claimed. |
| `jaffe2026.3` | 2026 | Deferred in favor of older questions; no BHV extension claimed. |
| `jaffe2026.4` | 2026 | Deferred in favor of older questions; no polytomy test claimed. |

The three selected questions were assigned to separate research agents. After the final literature correction, the two Mitchell questions are the first priorities for further original research; the star-posterior package records the prior resolution prominently. Each
receives its own directory and pull request. The shared catalogue files are not
changed, so the PR diff is confined to the question being reviewed.

## Relevant prior results that must not be rebranded

- Steel and Matsen (2007), DOI `10.1093/molbev/msm028`, pose the star-tree
  density question. Yang (2007), DOI `10.1093/molbev/msm081`, already develops
  the Laplace/Gaussian posterior characterization and numerical distribution
  summaries; Susko (2008), DOI `10.1080/10635150802302468`, gives further star-tree
  limiting-distribution theory. Steel’s author-maintained [conjecture list](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf), July 2018 version, page 5, marks SC1 solved; its May 2010 update credits Susko. That author formulation permits a joint **or** marginal density. The narrower joint-form novelty cannot be certified without the full Susko paper, which was not accessible in this audit. The package therefore records a literature-resolved original problem and offers only a proposed inverse-and-Jacobian refinement, not a new resolution claim.
- Yang and Zhu (2018), DOI `10.1073/pnas.1712673115`, already explain polarized
  posterior behavior under equally wrong models. This general mechanism is not
  a new result for the deferred non-clocklike question.
- Mitchell, Allman and Rhodes (2019), DOI `10.1214/19-EJS1576`, already introduce
  the Gaussian model-distance approximation and work out the particular T1/T3
  trinomial cases. The selected projects extend their stated directions, not
  the foundational method.
- Lin and Lindsay (1997), DOI `10.1016/S0167-7152(96)00096-X`, and Delmas (2003),
  DOI `10.1016/S0167-7152(03)00170-6`, already study Gaussian projections on
  convex and nonconvex cones. A first-general-cone-distribution claim is not made.

This record is a selection audit, not a claim to have solved every row of the
family or to have exhaustively certified novelty.

## Final duplicate check

Immediately before packaging, three separate GitHub searches across all open and closed PRs for the exact selected IDs (`steel2007-bayesian.1`, `mitchell2019.3`, `mitchell2019.5`) returned no matches. This supplements the initial complete PR and branch screen above.
