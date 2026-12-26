# Selection and novelty audit

Audit date: November 29, 2026 (America/Chicago).

## Original question

`shekhar2018.4`, exact family **Quartet inference**, theoretical, year 2018:

> Give a rigorous analysis of ASTRAL's data requirement in the presence of gene tree estimation error, accounting for gene tree inference requirements (heuristically a total of order f^-4).

Source: Shekhar, Roch and Mirarab, [DOI](https://doi.org/10.1109/TCBB.2017.2757930), Section 4.1; [author preprint](https://arxiv.org/abs/1704.06831). The quoted sentence is the user-provided repository's catalogue question; the manuscript paraphrases the source article.

## Repository exclusion screen

Snapshot base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The audit examined 308 remote refs (including `origin/HEAD`), 286 pull requests,
all-history file paths, and exact-ID research-document searches. No result directory,
prior PR target, or research attempt for `shekhar2018.4` was found in that snapshot.
This is a snapshot statement, not a claim about work created later by concurrent sessions.

Nearby questions were excluded:

| Question | Prior work |
|---|---|
| `shekhar2018.1`, `.3` | NJst short-branch/sample-complexity draft already in main |
| `shekhar2018.2` | Bipartition-cover work in [PR #182](https://github.com/vltanh/phylogenetics-open-questions/pull/182) |
| `wastral.2` | Hybrid support–length consistency work in [PR #155](https://github.com/vltanh/phylogenetics-open-questions/pull/155) |
| `tree-qmc.3` | Already literature-audited in [PR #19](https://github.com/vltanh/phylogenetics-open-questions/pull/19): Han–Molloy 2025 supports nonbinary gene trees. No duplicate result package was created. |

The present result is about finite sequence generation and whole-gene-tree inference;
it does not repackage the support–length error-channel analysis of `wastral.2`.

## Primary-literature search

Queries included exact paper/title and `ASTRAL finite sequence sample complexity`,
`ASTRAL gene tree estimation error rigorous`, `ASTRAL CFN sample complexity`,
`estimated gene trees sample complexity`, and the original `f^-4` discussion. Search
results and full available primary articles were checked for the question itself,
not merely matching keywords.

| Source | What is already established | Relation to this draft |
|---|---|---|
| [Shekhar–Roch–Mirarab 2018](https://arxiv.org/abs/1704.06831), §4.1 | Correct-gene-tree sample complexity and a simplistic unbiased quartet-error argument; finite-sequence `f^-4` is proposed heuristically. | Target question; no novelty claimed for the original concentration bound. |
| [Dasarathy–Nowak–Roch 2015](https://arxiv.org/abs/1404.7055) | A direct-sequence distance method with a full data-requirement analysis and better overall dependence on the short species branch. | Different pipeline; this draft does not claim `f^-4` is information-theoretically necessary. |
| [Roch–Nute–Warnow 2019](https://arxiv.org/abs/1803.02800), [DOI](https://doi.org/10.1093/sysbio/syy061) | Bounded-locus-length inconsistency of likelihood-based summary methods under the MSC+CFN framework. | Published negative result is credited. The present bound grows locus length and uses explicit NJ gene inference; it is not a new inconsistency theorem. |
| [Chan–Li–Scornavacca 2022](https://doi.org/10.1007/s00285-022-01786-4) | Quartet-summary error exponents and finite/asymptotic bounds from the gene-topology distribution. | Does not derive that distribution's bias from finite CFN sequences or supply the integrated-clock gene-error bound here. |
| [Zhang–Mirarab 2022](https://doi.org/10.1093/molbev/msac215) | Support-weighted consistency under MSC+Error and sample-complexity improvements under correct topologies. | Different model and objective; the present analysis permits arbitrary error bias and derives a mean error from sequences. |
| [Atteson 1999](https://doi.org/10.1007/PL00008277); [Mihaescu–Levy–Pachter](https://arxiv.org/abs/cs/0602041) | NJ safety radius, used as an established background theorem. | Fully credited, not claimed new or silently formalized. |
| [Hoeffding 1963](https://doi.org/10.1080/01621459.1963.10500830) | Concentration for independent bounded variables. | Fully credited analytic input. |

No source located in this search gave the specific integrated-hazard, joint
minimum–height finite-CFN analysis of this draft. Absence from a search does not
prove novelty; the result remains a **Partial research claim** pending independent
review. No authors were contacted and no publication or Palomar submission occurred.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
