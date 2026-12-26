# Question selection and primary-source screen

Screen date: 30 November 2026. Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The coordinating agent's current 213-PR index was searched for `peng2022`, `MAPCL`, and `btac679`; there was no selected-question overlap. Related PR 63 (unrooted metric density) and PR 47 (GLASS design/clade recovery) concern different observation models and results. No global question/status file is changed by this package.

## Exact selected question

`peng2022.1` is catalogued as theoretical further work in species-tree rooting, branch lengths, support and general methods. It asks to extend MAPCL speciation-time estimation beyond JC69 to GTR and submodels, suggesting Monte Carlo site probabilities or an approximation using expected gene-tree branch lengths. The original location is Section 4.3, page 5189.

## Sources and novelty boundary

| Primary source | What was checked and how it limits the claim |
|---|---|
| Jing Peng, David L. Swofford, Laura Kubatko, [Bioinformatics 2022](https://doi.org/10.1093/bioinformatics/btac679) | The exact JC69/common-θ MAPCL observation model and the authors' GTR extension request. The paper already reports PAUP* support for an expected-branch approximation. We do not present such an approximation as new. |
| Laura Kubatko, Alexander Leonard, Julia Chifman, [J. Theoret. Biol. 2024](https://doi.org/10.1016/j.jtbi.2024.111927) | Direct follow-up proving JC69 three/four-taxon time identification and analytical estimators. The catalog notes known population size for the time-identifiability formulas. JC69 time identification is credited, not reclaimed. |
| The earlier [2020 speciation-time preprint](https://doi.org/10.1101/2020.11.24.396424), available through [PDF mirror](https://scispace.com/pdf/identifiability-of-speciation-times-under-the-multispecies-hm6wf8ikfo.pdf) | The preprint discusses fixed substitution parameters and conjectured broader reversible extensions; its discussion of iterative θ estimation is not treated as proof that the final 2024 version has identical scope. |
| Elizabeth S. Allman, Colby Long, John A. Rhodes, [log-det paper 2019](https://doi.org/10.1137/18M1194134), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7643864/) | Reversible spectral decomposition, the exact pair coalescent integral, and Remark 4.3's common coalescent matrix correction. These ingredients are established background. The new derivation uses the full observable matrix-log difference and normalization to recover Q, followed by the MSC θ/time inverse. |
| Konrad Lohse, Richard J. Harrison, Nicholas H. Barton, [Genetics 2011](https://doi.org/10.1534/genetics.111.129569), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3213358/) | General coalescent generating-function/Laplace-transform calculations. Generic integration or resolvent recursion is not claimed as novel. |
| Jihua Wu, Edward Susko, [J. Theoret. Biol. 2010](https://doi.org/10.1016/j.jtbi.2009.12.022); the author's [dissertation, Chapter 4](https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/002/NR69867.PDF) | Related pairwise spectral identifiability with gamma-distributed substitution rates and an exceptional F81 class. That is a different mixture model. We credit the analogous two-rate reasoning rather than presenting spectral inversion generally as new. |
| [Phylogenomic models from tree symmetries, 2023](https://pmc.ncbi.nlm.nih.gov/articles/PMC10055469/) | Related reversible pair-matrix integral and topology-identifiability framework. It does not justify claiming the basic pair representation as new. |

Additional targeted searches covered MAPCL/GTR follow-ups, reversible MSC parameter identifiability, F81 third moments, and coalescent spectral resolvents. No retrieved source supplied the exact combined reconstruction package proved here. This is a bounded literature screen, not a guarantee that no unpublished or unindexed proof exists.

## Concrete contribution

The new package gives a rigorous alternative starting point for the requested general-model extension: unknown normalized reversible Q from two observed pair matrices; the common-population/age inverse when there are two nonzero decay rates; a complete one-rate pairwise fibre; and an explicit F81 population/age inverse from a finite-history third contrast. It derives the moments from the actual stationary finite-state pruning and coalescent histories. It does not complete MAPCL posterior optimization, approximate quartet likelihoods, or assert new JC69 time identifiability.

The adjacent catalog question `chifman2015.1` includes gamma and invariant-site mixtures and more general population parameters. The present one-class, common-population result is narrower; this PR is assigned only to `peng2022.1`.
