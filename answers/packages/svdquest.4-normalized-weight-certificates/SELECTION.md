# Selection and prior-work audit

Audit date: **29 November 2026**. Question: **`svdquest.4`**. Repository intake base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository exclusion check

The intake audit covered all 286 pull requests, including open and closed requests
(three API pages of 100, 100, and 86), and all 307 branch heads (four pages of 100,
100, 100, and 7). It examined branch root directories, commit-message prefixes,
PR titles and bodies, and exact question-ID mentions in files across all fetched
refs outside `questions.tsv` and `drafts.tsv`. There was no `svdquest.4` mention in
those prior-work records, including selection notes. The current main tree also
contained no directory for this question.

Other questions in this repository already contain weighted-quartet algorithms.
Those are prior work, not new achievements of this directory. In particular, this
package does not claim a new general weighted-quartet optimizer.

The initially considered `ane2011.1` was dropped when the all-branch audit found
that previous selection notes had already investigated it. No work product for
that question is included here.

## Literature searches and findings

Primary-source queries included:

- `SVDquest 2018 weighted MQSST SVD scores statistical support quartets`
- `weighted ASTRAL SVDquartets SVD score consistency weighted quartets`
- `"SVDquest" "weighted version"`
- `"SVDquartets" "weight" "exponential" "reciprocal"`
- `"weighted quartet" "stability" "radius"`
- `robust optimality interval weights combinatorial optimization fixed solution worst scenario`
- `Bryant Steel 2001 constructing optimal trees quartets constrained dynamic programming`

| Source | Relevant conclusion |
|---|---|
| [Vachaspati and Warnow, 2018](https://doi.org/10.1016/j.ympev.2018.03.006), Section 4.5 | Original proposal: retain and weight all three resolutions per quartet. |
| [Hasan et al., 2025](https://doi.org/10.1093/gbe/evaf159), RQ1 Experiment 3 and weight-generation section | Directly studies reciprocal/exponential SVD weights and support-based quartet distributions. This answers the broad proposal to study weighted SVD quartet amalgamation. |
| [Bryant and Steel, 2001](https://doi.org/10.1006/jagm.2000.1133) | Exact weighted quartet optimization under a supplied split constraint is established work. |
| [Mahbub et al., 2021, wQFM](https://academic.oup.com/bioinformatics/article/37/21/3734/6292084) | Weighted quartet amalgamation is already implemented. |
| [Zhang and Mirarab, 2022](https://doi.org/10.1093/molbev/msac215) | Uncertainty-weighted quartet inference has substantial prior algorithmic and theoretical treatment. |
| [Aissi, Bazgan, and Vanderpooten, 2009](https://doi.org/10.1016/j.ejor.2008.09.012) | Fixed-solution worst-case regret and interval uncertainty are standard robust-optimization concepts. |
| [Wascher and Kubatko, 2021](https://doi.org/10.1093/sysbio/syaa039) | Statistical foundations of SVDQuartets are separate from this deterministic certificate. |

The search did not establish a prior phylogenetic implementation of this precise
normalized-row certificate. That negative search finding is **not** a novelty proof.
The manuscript treats the robust-optimization reduction as established background
and claims only a transparent specialization, formalization draft, and exact
reference implementation.

## Decision and scope

The literature gate changes the nature of this deliverable: it records an answer
already in the literature and provides a useful additional certificate. The catalog
question is **resolved in the literature** by Hasan et al. (2025). The separate
normalized-interval certificate is **Claimed**, complete within its deterministic
scope, with a source-reviewed, uncompiled Lean draft. It should not be presented as
a new solution of the original proposal, a new scalable optimizer, or a new
statistical-consistency theorem.

The exact additional theorem covers independent positive evidence intervals, after
normalization, for any finite candidate family. It returns both a robust-uniqueness
criterion and an attaining adverse scenario. Its missing practical steps are
simultaneous statistical interval calibration, treatment of cross-quartet dependence,
and integration with a large-scale exact constrained optimizer.

## Follow-up consistency check (30 November 2026)

The original proposal to study weighted SVD quartet amalgamation is **resolved in
the literature**. The separate robustness certificate is **Claimed** within its
stated deterministic scope. Further primary-source searches for
SVD score transforms, weighted consistency, linked sites, and rate mixtures found:

- [Wascher and Kubatko (2021)](https://doi.org/10.1093/sysbio/syaa039) already prove
  quartet consistency for CIS and multilocus sampling.
- [Allman, Long, and Rhodes (2024)](https://doi.org/10.1137/23M1558872), Theorem 3.5,
  extends consistency to generic parameters of the ultrametric exchangeable model
  and analytically parameterized submodels with the required JC limit. The 2023
  preprint is now published in SIAM Journal on Applied Algebra and Geometry 8, 114–137.
- [Mahbub et al. (2021)](https://academic.oup.com/bioinformatics/article/37/21/3734/6292084),
  Theorem 2, gives the familiar quartet-dominance argument for the weighted objective
  using gene-tree-frequency weights. It does not prove every heuristic correct.

Consequently, strictly decreasing positive score transforms, followed by exact
optimization over a family containing the truth, inherit existing quartet guarantees
for a fixed decisive quartet collection. This remains true when the transforms are
data-dependent. The paper records this as a credited consequence, with only its
deterministic order-preservation step added to the Lean draft. A fixed-temperature
version would be an unnecessarily narrow restatement, not a novel research result.
No new claim is made about nonidentifiable exceptional parameters, arbitrary estimated
support weights, or the published heuristic implementations.
