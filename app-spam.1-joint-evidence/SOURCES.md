# Literature and source-fidelity audit

**Question:** `app-spam.1`, Blanke and Morgenstern, *App-SpaM: phylogenetic placement of short reads without sequence alignment*, Bioinformatics Advances 1(1):vbab027, published October 13, 2021.

Primary full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC9710606/
Publisher: https://doi.org/10.1093/bioadv/vbab027

The paper explicitly stores filtered SpaM counts `s(Q,S)` and mismatch-based JC distances `d(Q,S)` per query-reference pair. The filter accepts scores *strictly greater than threshold*, ordinarily HOXD70 nucleotide substitution scores; a read occurrence can participate in several filtered SpaMs. The placement heuristics separately use counts or inferred distances. The Discussion says that combining them may improve placement and express uncertainty. These details invalidate assumptions that all retained matches are independent or that retention depends only on Hamming distance in the real implementation.

## Later work and prior art

- Matsen, Kodner and Armbrust (2010), *pplacer*, https://doi.org/10.1186/1471-2105-11-538 . Bayesian and ML placement weights already exist. Posterior normalization, MAP risk and credible-set logic are textbook probability, not novel generic results.
- Blanke and Morgenstern (2021), above, is the source of the specific missing combination and uncertainty output.
- *Metagenomic analysis using phylogenetic placement—a review of the first decade* (2022), https://doi.org/10.3389/fbinf.2022.871393 . Notes App-SpaM's single-placement/uncertainty limitation.
- Sapci et al. (2026), *krepp: a k-mer-based maximum pseudo-likelihood method for estimating read distances and genome-wide phylogenetic placement*, https://doi.org/10.1186/s13059-026-03999-y . Already uses pseudo-likelihood and placement statistical comparisons. It is neither App-SpaM's count+distance joint likelihood nor a proof of its calibration, but prevents a general claim that alignment-free likelihood-based placement is new.
- Repository PR #416 `leimeister2017.1`: explicit reserved-probe FSWM selection calibration. The original greedy assignment and general high-divergence bias are not solved by the present paper; this research does not replicate its estimator.
- Repository PR #442 `hasan2022.1`: exact local factor for joint tree-score covariance and Gaussian-surrogate sampling. The supplied finite categorical likelihood here differs, with the dependence inside an observation block retained exactly.
- Repository PR #76 `pplacer.1`: sharp expected-distance uncertainty corrections given edge distributions. This is downstream placement dispersion, not statistical calibration of spaced-word evidence.
- Blanke's *Alignment-free Phylogenetic Placement* dissertation, https://ediss.uni-goettingen.de/bitstream/11858/14554/1/PhDThesis_MBlanke.pdf, was indexed and its chapter headings surfaced; we did not establish novelty against a line-by-line reading of its complete thesis.

Targeted literature searches used the original App-SpaM question language, combinations of match count/distance/uncertainty/likelihood, and later 2026 krepp model and source. No full algorithm computing the exact correlated App-SpaM joint posterior from overlapping HOXD70-filtered matches was found. This *negative search is bounded*, not a novelty certificate. The present theorem is explicitly a finite mathematical model, not that unresolved biological implementation.

## Exact scope and model caveats

1. General model: outcomes per independent query block may contain all reference outcomes jointly, making cross-reference dependence exact. The conditional probability table is supplied, not inferred. Nothing is factored across reference genomes.
2. Special model: count-based acceptance of binomial mismatch categories and independent homology opportunities. Real HOXD70 scores depend on nucleotide substitution identities; those require richer retained categories or an exact fitted categorical emission law.
3. Exact calibration: Bayesian marginal calibration under a correctly specified model/prior. No model-free frequentist guarantee or robustness to misspecification.
4. Computational: posterior evaluation costs `O(B|E|)` arithmetic operations *once the conditional laws are supplied*. Their construction, edge/length grid approximation and bit costs are not hidden.
5. Biological: no comparison of tree placement error on real reads, no support for global greedy assignment or arbitrary overlapping windows, and no universal accuracy advantage over APPLES, pplacer, or krepp is claimed.
