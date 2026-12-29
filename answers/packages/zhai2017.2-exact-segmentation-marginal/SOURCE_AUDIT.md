# Selection and source audit

Reviewed 29 November 2026.

## Why this question

`zhai2017.2` asks for the exact segmentation-summation dynamic program under GeoPIP. It has a concrete, bounded implementation target but an unbounded latent-state space because empty blocks can occur arbitrarily many times. It was selected over older statistical-alignment requests that demand whole new evolutionary model families, or the elementary coordinate-ascent portion of `thorne1991.2`.

The result uses arbitrary alignment length, arbitrary finite category count, and supplied PIP likelihoods from an arbitrary finite tree. It is not a fixed-size calculation.

## Primary sources inspected

1. Zhai and Bouchard-Côté, *A Poissonian Model of Indel Rate Variation for Phylogenetic Tree Inference*, Systematic Biology 66 (2017), 698–714; [DOI](https://doi.org/10.1093/sysbio/syx033), [author manuscript](https://www.stat.ubc.ca/~bouchard/pub/Zhai2017Poissonian.pdf). The author-hosted manuscript defines the law in Equation (3) and explicitly leaves the infinite-empty-block summation to future work in its “Efficient phylogenetic inference” section, printed manuscript pages 12–13 (published page 702). The paper already asserts efficient DP should be possible and suggests how to reduce the infinite sum. Our result implements that suggestion rather than first proving that any efficient algorithm exists.
2. [Authors’ GeoPIP code](https://github.com/yzhai220/geopip), inspected at `2efd83a97fd277537fd9a518da1e722e18bd9200` (2017-12-16). `src/geopip_msa.py` implements `llh_max_geo_dp`, explicitly a maximum-likelihood segmentation routine. The inspected repository did not provide the sum-over-empty-segments implementation developed here.
3. Bouchard-Côté and Jordan, *Evolutionary inference via the Poisson Indel Process*, PNAS 110 (2013), 1160–1166; [primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC3557041/), [DOI](https://doi.org/10.1073/pnas.1220450110). Its stochastic process and pruning formula are background inputs, not newly proved results.
4. Mohri, *Generic Epsilon-Removal and Input Epsilon-Normalization Algorithms for Weighted Transducers*, IJFCS 13 (2002), 129–143; [author-affiliated publication record](https://research.google/pubs/generic-e-removal-and-input-e-normalization-algorithms-for-weighted-transducers/), [DOI](https://doi.org/10.1142/S0129054102000996). This credits the general weighted epsilon-elimination framework.

Targeted searches for “GeoPIP summation empty”, “GeoPIP marginal segmentation algorithm”, and the paper title found the original work and later uses of PIP, but did not establish an earlier explicit version of the formula/package here. This search is not a proof of novelty or an exhaustive literature audit.

## Established and remaining

Established in the mathematical draft: canonical weak-composition encoding; exact convergent elimination of all empty blocks; a finite recurrence uniquely determining the likelihood; division-free treatment of `rho=1`; posterior visible and total block-count moments; runnable rational/log-space evaluators.

Still external: the PIP stochastic-process-to-block-probability theorem; upstream pruning and parameter fitting; joint MSA/tree inference; matrix elimination for correlated segment categories (`zhai2017.7`); biological performance; exhaustive priority checking; Lean compilation and Comparator validation.
