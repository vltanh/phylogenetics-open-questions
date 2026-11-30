# Selection, prior work, and contribution audit

Audit date: 29 November 2026, America/Chicago. Repository snapshot: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection

The exact catalogue family **Quartet inference** contains **55 theoretical rows**. The audit inspected main, 308 remote refs, all-history file paths, research prose on remote branches, and 286 PR titles/bodies, including closed PRs. It excluded 12 questions with an existing approach or an already recorded literature resolution and deferred `wastral.1` because its intended results overlap the existing hybrid-weighting package. The complete evidence matrix is in [research/repository-audit.md](research/repository-audit.md), with machine-readable records in [research/repository-audit.json](research/repository-audit.json).

The active priorities were:

1. `shekhar2018.4`: a long-standing, specific data-requirement question, with potential for a sequence-level result.
2. `rhodes2020.6`: a precise proposed extension for which a rigorous algorithm, sharp cutoff, and missing-data guarantee are within reach.
3. `rhodes2020.8`: a structural comparison between quartet-distance aggregation and quartet optimization.

These were assigned to separate research tracks. This PR contains only `rhodes2020.6`.

## Already answered candidates, excluded

- `willson1999.1`: trusted-quartet logarithmic insertion was already recorded as published in the repository's [PR 87](https://github.com/vltanh/phylogenetics-open-questions/pull/87) and [PR 34](https://github.com/vltanh/phylogenetics-open-questions/pull/34) research ledgers. It is not new work here.
- `tree-qmc.3`: [PR 19](https://github.com/vltanh/phylogenetics-open-questions/pull/19) already records the nonbinary extension in Han and Molloy's [2025 weighted TREE-QMC paper](https://doi.org/10.1093/sysbio/syaf009), Appendix B. It is answered in the literature and was not repackaged as a new result.
- Existing approaches to sparse DISTIQUE anchoring, ASTRAL contraction, EQS reconstruction, NJst short branches, bipartition coverage, confidence-weighted QDS, and hybrid quartet weights were excluded.

## Primary-source findings for this question

The detailed search is in [research/rhodes2020-6-literature.md](research/rhodes2020-6-literature.md).

| Source | Established contribution | Boundary relevant here |
|---|---|---|
| [Rhodes 2020](https://doi.org/10.1109/TCBB.2019.2917204), Theorem 2, Theorem 3, Remark 16 | Nonbinary quartet metrization; binary QDC consistency; explicit suggestion of a near-equality cutoff | The cutoff idea and nonbinary metric are credited, not claimed new |
| [Sayyari–Mirarab 2018](https://doi.org/10.3390/genes9030132) | Quartet-frequency polytomy tests | Testing an edge at fixed significance does not itself yield eventual exact recovery of hard polytomies |
| [Allman–Baños–Rhodes 2019](https://doi.org/10.1186/s13015-019-0159-2), Theorem 36 | Changing significance levels in NANUQ consistency | The theorem assumes binary species networks; the general technique is established |
| [Yourdkhani–Rhodes 2020](https://doi.org/10.1007/s11538-020-00773-4), Theorem 5.3 | Weighted QDC consistency | The stated species-tree hypothesis is binary |
| [Official MSCquartets QDC documentation](https://search.r-project.org/CRAN/refmans/MSCquartets/html/QDC.html) | Existing software interface | The `omit` option concerns unresolved input gene trees, not exact recovery of species-tree polytomies |
| [Hoeffding 1963](https://doi.org/10.1080/01621459.1963.10500830) | Coordinate concentration for independent bounded observations | Used as a published analytic input, not a new inequality |

Searches included QDC, Quartet Distance Consensus, nonbinary/non-binary, polytomy, cutoff, threshold, shrinking significance, consistency, and MSCquartets, using primary articles and official documentation. No direct published closure of this exact cutoff-and-reconstruction question was found. The search is bounded and cannot prove novelty.

## Additional conceptual overlap check

The existing `nanuq-plus.3-sharp-error-regions` package studies unknown stochastic error channels, distance from tree/cut concordance-factor loci, and preservation of those loci. Its coordinate-uncertainty calculations do not solve the hard-star versus resolved-quartet decision problem with a full QDC reconstruction guarantee. This package does not repeat its channel classification or tree/network ambiguity claims.

## Claimed advance and remaining work

The claimed new finite result is an exact robustness characterization: the one-sided rule recovers every resolved quartet with gap `g > 3ε`, and no classifier uniformly succeeds at radius `ε ≥ g/3`. The remaining main targets transfer this result through finite families, arbitrary nonnegative event weights, and eventual convergence. The paper combines these with cited MSC, concentration, and additive-tree results to give the intended ideal-input QDC extension with heterogeneous quartet coverage.

The source-level Lean draft covers those finite targets and agrees with the numbered paper statements. It does not formalize the full stochastic graph process or the published analytic and graph reconstruction bridges. These remaining certification steps are explicitly recorded as **Partial**, rather than hidden in a claim of complete end-to-end formalization. Analysis under gene-tree estimation error and an empirical comparison with existing tests remain separate research tasks.
