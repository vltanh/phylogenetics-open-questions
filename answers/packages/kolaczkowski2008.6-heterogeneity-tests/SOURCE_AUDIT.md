# Source audit for kolaczkowski2008.6

| Source and location | Relevance |
| --- | --- |
| [Kolaczkowski and Thornton 2008](https://doi.org/10.1093/molbev/msn042), last Discussion paragraph, pp. 1064–1065 | They list topology, branch lengths, substitution matrix, state frequencies, invariant sites and gamma-distributed rates. They seek statistically testable models that vary these across sites, lineages, or both. This is broader than fitting the mixed-branch-length model or adding more classes. |
| [Crotty et al. 2020](https://doi.org/10.1093/sysbio/syz051), Eq. (1), Software/Table 1 and Model selection | GHOST uses one shared topology and latent classes with separate edge lengths. Substitution parameters and frequencies can be class-linked or unlinked, and GTR+FO+H and GTR+FO*H are concrete examples. Their empirical comparison uses information criteria to rank models. The comparison provides no calibrated test of the block equalities. |
| [Blanquart and Lartillot 2008](https://doi.org/10.1093/molbev/msn018), CAT–BP model and posterior predictive tests | A direct combined site- and lineage-composition framework, joining CAT and the breakpoint model. They compare GTR, CAT, BP and CAT–BP by posterior predictive fit and cross-validation. |
| [Zhou et al. 2010](https://doi.org/10.1093/molbev/msp248), Model and Posterior Predictive Discrepancy Tests | Joint site profiles and covarion-style changes in rates. Primary precedent for assessing multiple modes of heterogeneity under a single model. |
| [Weiss 2003](https://doi.org/10.1093/molbev/msg073), Tests for homogeneity, and [Whelan et al. 2011](https://doi.org/10.1093/molbev/msq215), likelihood-ratio analysis | Specific earlier tests address lineage substitution homogeneity using simulated calibration and covarion shifts using fitted model comparisons, respectively. Their statistical hypotheses and scopes differ from simultaneous composite tests of the tied blocks here. |
| [McCarthy et al. 2026](https://doi.org/10.1093/sysbio/syag040), Eqs. (4)–(6), GFmix implementation and Table 5 | Branch-specific multipliers for two amino-acid groups apply across the LG mixture profiles and discretized gamma rate categories. GFP estimates the two multipliers per branch with other quantities fixed at the homogeneous fit. GFF jointly estimates the multipliers, edge lengths, mixture weights, and gamma shape. The LG+C20+Gamma baseline is treated as nested and likelihood-ratio results are stated using parameter-count degrees of freedom. This answers a narrower practical model-construction and assessment question. No uniform finite-sample boundary calibration across arbitrary tied-block nulls is established there. |
| [Crotty and Holland 2022](https://doi.org/10.1093/sysbio/syac003), partition and mixture experiments, [Liu et al. 2023](https://doi.org/10.1093/sysbio/syac081), simulation design and results, and [Ren et al. 2025](https://doi.org/10.1093/molbev/msae264), MixtureFinder model selection | These analyze the behavior of information criteria for heterotachy and mixtures. They do not produce finite-sample simultaneous significance guarantees for the component ties. |
| [Susko, Lanfear and Roger 2026](https://doi.org/10.1093/sysbio/syag013), marginal and conditional information criteria, and [Ren et al. 2026](https://doi.org/10.1093/sysbio/syag091), accepted abstract | The first explains why ordinary AICs based on different likelihood sample spaces are unsuitable for direct comparison and proposes common-scale scores. The second compares empirical fits with a marginal AIC and other approaches. These results are distinct from uniform tests for model membership. |
| [Wasserman, Ramdas and Balakrishnan 2020](https://doi.org/10.1073/pnas.1922664117), §8 | Direct prior work for sequential universal inference, including irregular families and predictable numerator likelihoods. The draft uses this validity argument, with a shared process for all tested families and a phylogenetic continuous-null upper certificate. |
| [Felsenstein 1981](https://doi.org/10.1007/BF01734359), substitution process and pruning | The F81 law and conditional pruning recursion are credited. The new calculation bounds the likelihood across continuous tied interval-simplex parameter boxes. |

Repository history and all-state PR searches checked the stable ID, paper
name, heterotachy, GHOST, universal inference and interval pruning. No exact
prior answer for this ID appeared. Adjacent kolaczkowski2008.3 concerns
native GHOST and mixed-branch-length optimization and was assigned
separately. [#308](https://github.com/vltanh/phylogenetics-open-questions/pull/308)
uses universal inference and continuous certificates for network
quartet concordance factors. [#970](https://github.com/vltanh/phylogenetics-open-questions/pull/970)
uses interval-valued indel states in a tree HMM.
The repository's cavender1978.5 package tests a binary quartet contrast
under independent pairs and a different null family. None supplies the
continuous across-parameter pruning bound or the tied-block decisions here.
