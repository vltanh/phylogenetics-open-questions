# Selection record: nipperess2013.1

This is priority 1 in the placement batch. Each selected question has its own directory and independent branch.

## Audit snapshot

The selection used `questions.tsv` at repository commit `0960bcc7ac47dc7e28b8be676aaefecac5665507` on 2026-11-29. It contains 167 placement entries classified as theoretical: 162 marked open, three partial, and two solved. Catalogue labels were treated as leads, then checked against sources and existing repository work.

The repository, fetched branches, recent PR collection, and targeted prior-work search were checked before selecting these questions. The following were excluded because existing work already covered them:

| Question | Existing work |
| --- | --- |
| `pplacer.1` | PRs [7](https://github.com/vltanh/phylogenetics-open-questions/pull/7) and [76](https://github.com/vltanh/phylogenetics-open-questions/pull/76) |
| `mccoy2013.1` | PRs [7](https://github.com/vltanh/phylogenetics-open-questions/pull/7), [62](https://github.com/vltanh/phylogenetics-open-questions/pull/62), and [67](https://github.com/vltanh/phylogenetics-open-questions/pull/67) |
| `matsen2013-closest-leaf.3` | PRs [7](https://github.com/vltanh/phylogenetics-open-questions/pull/7) and [71](https://github.com/vltanh/phylogenetics-open-questions/pull/71) |
| `evans2012.1` | PR [70](https://github.com/vltanh/phylogenetics-open-questions/pull/70) |
| `zhang2013.4` | PR [64](https://github.com/vltanh/phylogenetics-open-questions/pull/64) |

No existing question directory or PR for the three selected IDs was found in that check. Concurrent work can change this inventory.

## Priority

| Order | Question | Why this target | Intended boundary |
| --- | --- | --- | --- |
| 1 | `nipperess2013.1` (2013) | Exact nonlinear rarefaction moments can replace repeated random subsampling with a count dynamic program. | Order-one diversity on arbitrary finite rooted clock trees; the sample-dependent nonclock normalizer and order two remain separate questions. |
| 2 | `nipperess2013.2` (2013) | An inverse characterization describes precisely which information a complete mean rarefaction curve retains, with a recovery procedure. | Active branch-length spectra; this is not topology reconstruction from the mean curve. |
| 3 | `misa.7` (2020) | The original identifiability question admits a source-model obstruction for arbitrarily many references and a finite sufficient recovery condition. | A hidden cherry at a known attachment vertex; unknown attachment and separated constituents remain open here. |

The older 2008–2011 suggestions largely ask for software integration, alignment improvements, or new statistical models requiring empirical assumptions. They were not selected ahead of problems with a concrete mathematical endpoint. The 2012 Gaussian-tail-rate problem was deferred because a useful source-specific improvement requires a separate spectral and asymptotic literature audit. Previously implemented length-PCA and coverage-based rarefaction directions were not recycled.

## Evidence and scope

- Nipperess–Matsen, *The mean and variance of phylogenetic diversity under rarefaction* (2013), [doi:10.1111/2041-210X.12042](https://doi.org/10.1111/2041-210X.12042).
- Hsieh–Chao, *Rarefaction and Extrapolation: Making Fair Comparison of Abundance-Sensitive Phylogenetic Diversity among Multiple Assemblages* (2017), [doi:10.1093/sysbio/syw073](https://doi.org/10.1093/sysbio/syw073).
- Balaban–Mirarab, *Phylogenetic double placement of mixed samples* (2020), [doi:10.1093/bioinformatics/btaa489](https://doi.org/10.1093/bioinformatics/btaa489).

Classical tools such as finite subset counting, convolution, binomial inversion, and Rolle's theorem are not claimed as new. The accompanying manuscript and source audit identify the precise source-specific statements. A bounded search did not establish a published exact duplicate; it does not certify literature priority. The packages are research drafts, and the remaining broader problems are stated explicitly.
