# Selection record

Snapshot: `vltanh/phylogenetics-open-questions`, main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`; screened 2026-11-29.
The exact catalogue family is **Direct sequence-based inference**, in the
**species-tree** hub. It contains 59 theoretical questions, including two
catalogued as solved. We selected older questions with a concrete route to an
algorithm or a structural theorem, rather than starting with the 2025--2026 items.

## This batch

| Priority | Question | Original year | Intended contribution |
|---|---|---:|---|
| 1 | `metal.1` | 2015 | A nonclock consistency and finite-data guarantee for independent population-specific mutation-rate mixtures. |
| 2 | `pomo.1` | 2015 | An exact sampling-rank formula and a state-dimension obstruction for likelihood-preserving reductions. |
| 3 | `ane2011.4` | 2011 | Quadratic exact collapse of a spatial Dirichlet refresh prior, with clade-frequency uncertainty. |

Each question has an independent directory and PR. The priority reflects potential
impact and proof maturity among the longstanding candidates, not publication age
alone. The work is research in draft: source review and computations do not certify
novelty, human peer review, or Lean kernel acceptance.

## Excluded previous work

The repository's fetched branch roots, open/closed PR records, and available earlier
session records were checked. No directory for `metal.*`, `pomo.*`, or `ane2011.*`
was found on those branches. In particular, the following directly relevant work
was excluded from this batch:

- `smrt.1` and `smrt.2`: PRs [68](https://github.com/vltanh/phylogenetics-open-questions/pull/68) and [58](https://github.com/vltanh/phylogenetics-open-questions/pull/58).
- `svdquartets.1`, `long2019.3`, and `allman2019.1`: prior PR [8](https://github.com/vltanh/phylogenetics-open-questions/pull/8).
- `svdquartets.2`: PR [96](https://github.com/vltanh/phylogenetics-open-questions/pull/96).
- `chifman2015.2`: PR [95](https://github.com/vltanh/phylogenetics-open-questions/pull/95).
- `wascher2021.1` and `wascher2021.4`: PR [103](https://github.com/vltanh/phylogenetics-open-questions/pull/103).
- `roch2015.1`: PR [66](https://github.com/vltanh/phylogenetics-open-questions/pull/66).

Prior PoMo Lie-algebra work in PR [11](https://github.com/vltanh/phylogenetics-open-questions/pull/11)
was also distinguished from the sampling/minimal-state question considered here.
This is a recorded search scope, not a claim that all unpublished work is known.

## Stopped routes and boundaries

The initial `ane2011.1` topology-run-length route was stopped at the literature
screen: [Deng, Song and Nielsen (2021)](https://doi.org/10.1016/j.tpb.2021.06.003)
and [McKenzie and Eaton (online 2025, issue 2026)](https://doi.org/10.1093/sysbio/syaf059)
already address topology-change rates and approximate waiting laws. No new theorem on that question is claimed. The
remaining exact run-length/taxon-count question was not converted into an easier
claim; effort moved to `ane2011.4`.

The published PoMo implementation in IQ-TREE, rate-heterogeneity extensions, and
full-state identifiability results are prior art, not results of this batch. The
Dirichlet refresh linkage kernel is also prior art. The respective papers explain
which sampling theorem or collapsed algorithm is being proposed as new.

For METAL, published nonclock counterexamples with a shared locus-wide rate rule
out a blanket guarantee under arbitrary rate dependence. The positive result
therefore states independence across population edges explicitly. Published
clock-mixture consistency and deterministic nonclock log-det theory are credited.

Further source-by-source comparisons, hypotheses, established results, and
remaining questions are in the manuscript and README of each directory.
