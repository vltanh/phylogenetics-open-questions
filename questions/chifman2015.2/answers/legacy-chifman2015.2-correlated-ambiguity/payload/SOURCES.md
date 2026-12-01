# Primary sources and prior-work boundary

1. Chifman and Kubatko (2015), *Identifiability of the unrooted species tree topology under the coalescent model with time-reversible substitution processes, site-specific rate variation, and invariable sites*. DOI: <https://doi.org/10.1016/j.jtbi.2015.03.006>; author preprint: <https://arxiv.org/abs/1406.4811>. The source of `chifman2015.2`; Section 7 proposes ambiguity/multiple-individual/non-DNA extensions. The theoretical state count was already arbitrary. The paper does not assert correctness for arbitrary correlated observation errors.
2. Chifman and Kubatko (2014), *Quartet inference from SNP data under the coalescent model*. DOI: <https://doi.org/10.1093/bioinformatics/btu530>. Original score construction and empirical procedure.
3. Allman, Long, and Rhodes (2024), *Phylogenomic Models from Tree Symmetries*. DOI: <https://doi.org/10.1137/23M1558872>; author preprint: <https://arxiv.org/abs/2303.07383>. The exchangeability framework and nonsingular leaf transformations make fixed-channel rank preservation an established idea, not a new contribution of this package.
4. Wascher and Kubatko (2021), *Consistency of SVDQuartets and Maximum Likelihood for Coalescent-Based Species Tree Estimation*. DOI: <https://doi.org/10.1093/sysbio/syaa039>. Existing consistency results and finite-data context.
5. Official SVDQuartets software page: <https://www.asc.ohio-state.edu/kubatko.2/software/SVDquartets/>. The official page directs users to PAUP*. Existing ambiguity and multiple-individual functionality must not be presented as newly implemented here.
6. Smithsonian analysis workflow with PAUP* option listing: <https://github.com/Smithsonian/Fabaceae_Phylogenomics_workflow/blob/master/SVDquartets.md>. Records `ambigs=missing|distribute` and species partition options. This supports the implementation context, not a new mathematical claim.
7. Dissanayake et al. (2022), empirical skink analysis, Section 2.7. DOI: <https://doi.org/10.1002/ece3.8627>; full text: <https://pmc.ncbi.nlm.nih.gov/articles/PMC8928872/>. This primary study reports individuals grouped by locality, standard ambiguity codes, and PAUP* with `ambigs=distribute`. It directly supports the software-use statement in the paper, without asserting correctness under every observation mechanism.

Searches on 29 November 2026 covered SVDQuartets with ambiguity, IUPAC coding, correlated errors, genotype errors, observation channels, recoding, and inconsistency. No identical seed-pair construction was located. This is a targeted literature review, not exhaustive novelty certification.

Repository PR #8 was inspected. Its `long2019.3-svd-separation` package concerns invertible recoding and nonidentification of a Gram-model class by rank summaries. The present construction uses actual support-compatible ambiguity codes and correlated mixtures of nonsingular channels to produce strict wrong-quartet rank-score preferences. It is not a restatement of that recoding result.

## Parked routes

- Merely showing that a fixed full-rank observation channel preserves flattening rank was rejected as established linear algebra and already within the later exchangeability framework.
- Merely extending the state alphabet was rejected because the 2015 theorem already allows general state counts.
- Uncalibrated ambiguity recovery was not claimed. The correction theorem assumes known channels and recorded design labels; it does not prove those labels necessary for every mechanism. A known joint pooled channel may itself be invertible.
- The exact optimal spectral gap is unnecessary to the counterexample. A uniform rational inverse-norm certificate closes the required score comparison without relying on a numerical eigensystem.
