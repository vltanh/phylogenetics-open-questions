# Source, novelty and selection record

## Exact question

- Catalogue: ahola2006.2, alignment / Alignment quality, theoretical, 2006.
- Original: Ahola, Aittokallio, Vihinen and Uusipaikka, *A statistical score for assessing the quality of multiple sequence alignments*, BMC Bioinformatics 7:484.
- DOI: https://doi.org/10.1186/1471-2105-7-484
- Full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC1687212/
- Source location: Discussion, p. 12. The authors propose sequence weighting to account for evolutionary relationships. Equations (5)–(7) standardize score-matrix rows using the multinomial covariance and take a maximum. The original significance calculation estimates the joint upper tail of that statistic. [Original article](https://pmc.ncbi.nlm.nih.gov/articles/PMC1687212/)

## Previously worked questions

The root session screened the repository's 113 available remote refs and existing PR history before selection. No directory for ahola2006.2 was present. The agent independently searched every then-available remote tree for ahola2006 and misof2009 directories and found none. Existing edit-distance, alignment-optimality, heuristic-cycle, GTR-likelihood and posterior-mask projects were excluded.

## Literature checked on 29–30 November 2026

1. **Ahola et al. (2008), Model-based prediction of sequence alignment quality.** https://doi.org/10.1093/bioinformatics/btn414  
   The same authors' follow-up still uses the multinomial covariance in section 2.3. Ahola's 2008 dissertation, *Statistical Methods for Conservation and Alignment Quality in Proteins*, chapter 5, p. 44, explicitly proposes using weighted residue frequencies following Pei and Grishin's AL2CO. That prior proposal covers weighting the profile. This package supplies the corresponding null covariance and scalar criterion for a known tree and fixed weights. [Ahola's dissertation](https://www.utupub.fi/bitstream/10024/42522/1/AII228.pdf#page=45) · [Pei and Grishin](https://doi.org/10.1093/bioinformatics/17.8.700)

2. **Newberg, McCue and Lawrence (2005), The relative inefficiency of sequence weights approaches in determining a nucleotide position weight matrix.** https://pmc.ncbi.nlm.nih.gov/articles/PMC1479456/  
   Already derives the equal-input covariance and GLS optimal sequence weights, and explicitly discusses negative weights. These are prior art. The initial plan to package generic GLS or its KKT conditions was abandoned for this reason.

3. **Bartoszek (2016), Phylogenetic effective sample size.** https://www.sciencedirect.com/science/article/pii/S002251931630159X  
   Explains that effective sample size is parameter dependent and develops phylogenetic definitions for continuous-trait processes. The general warning that one sample-size number may be inadequate is prior art.

4. **De Maio et al. (2021), A phylogenetic approach for weighting genetic sequences.** https://doi.org/10.1186/s12859-021-04183-8  
   Gives efficient phylogenetic novelty weights and discusses conservation/alignment applications. This package accepts supplied weights and does not claim to invent phylogenetic sequence weighting.

5. **Hockenberry and Wilke (2019), Phylogenetic weighting does little to improve the accuracy of evolutionary coupling analyses.** https://pmc.ncbi.nlm.nih.gov/articles/PMC6818970/  
   Warns against assuming empirical benefit from weighting and discusses effective-sequence scaling. Our draft makes no empirical improvement claim.

Targeted searches included combinations of maxZ, phylogenetic weights, covariance, scalar effective sample size, spectral rates and equal-input models. No matching complete all-direction iff theorem was located. This is a targeted literature review, not exhaustive priority certification.

## Claimed contribution and boundary

- A complete scalar-normalization characterization for all scoring directions under supplied stationary reversible spectral kernels, including exact-clone degeneracy.
- Explicit matrix reconstruction proving that the single-rate class is the equal-input class.
- Sharp modal variance envelope and a concrete linear-tree-time evaluator.
- An exact criterion for a fixed scoring family, with a literal DNA example showing that it differs from the all-direction criterion.

Standard finite covariance algebra, reversible spectral decomposition, phylogenetic weighting, GLS, and the idea of tree dynamic programming are background. The draft's original contribution for review is the precise combination and characterization above.

## Checkpoint and remaining work

The generic GLS/nonnegative-QP track was parked because its central ingredients were already known. The nonnegative exact-weight optimization problem was not claimed solved. The fallback Misof questions were screened but not developed here.

The covariance result assumes the tree, model, and weights are supplied. The original question remains partial because the upper tail of the standardized maximum needs separate calibration. Weight selection, uncertainty in estimated trees or models, and biological validation also remain open.
