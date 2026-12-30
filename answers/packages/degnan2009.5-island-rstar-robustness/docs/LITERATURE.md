# Literature and novelty audit

Audit dates: 29–30 November 2026. Only primary papers and the named standard CTMC reference support the mathematical interpretation.

| Source | What is already known | Relation to this package |
|---|---|---|
| Degnan, DeGiorgio, Bryant, Rosenberg (2009), *Properties of Consensus Methods for Inferring Species Trees from Gene Trees*, [DOI](https://doi.org/10.1093/sysbio/syp008), [author PDF](https://rosenberglab.stanford.edu/papers/DegnanEtAl2009-SystBiol.pdf) | R* consistency under the ordinary MSC; the Conclusions on journal p. 47 ask about ancestral population structure. | Original question `degnan2009.5`. |
| Slatkin, Pollack (2008), *Subdivision in an Ancestral Species Creates Asymmetry in Gene Trees*, [DOI](https://doi.org/10.1093/molbev/msn172), [abstract](https://pubmed.ncbi.nlm.nih.gov/18689871/) | A structured ancestor can make one discordant three-taxon topology more probable than the true one. | This phenomenon is credited background. The exact fixed-epoch contrast is not claimed as a discovery of anomalous triples. |
| DeGiorgio, Rosenberg (2016), *Consistency and inconsistency of consensus methods ... ancestral population structure*, [DOI](https://doi.org/10.1016/j.tpb.2016.02.002), [author PDF](https://rosenberglab.stanford.edu/papers/DeGiorgioRosenberg2016-TPB.pdf) | Corollary 9 proves that R* and rooted-triple consensus can be positively misleading in their ancestral-structure model. The paper also treats several other consensus methods and GLASS/Maximum Tree. | The original qualitative robustness obstruction has a published answer. Our package retains only the narrower new quantitative scope. |
| Koch, DeGiorgio (2020), *Maximum Likelihood Estimation ... Ancestral Population Structure*, [DOI](https://doi.org/10.1093/gbe/evaa022), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7061232/) | TASTI explicitly models ancestral structure and gives more general two-deme rate matrices and likelihood expressions. | We do not claim the first structured-coalescent inference method or the first topology calculation. |
| Norris (1997), *Markov Chains*, [DOI](https://doi.org/10.1017/CBO9780511810633), [author's section 2.8](https://www.statslab.cam.ac.uk/~jrn10/Markov/s28.pdf) | Finite CTMC forward equations and matrix-exponential interpretation. | Cited background bridge from the explicit finite generator to a stochastic genealogy; the new scalar ODE proof is included in Lean. |

## Claimed extension

For any fixed D >= 2, symmetric island epochs, and arbitrary conditional initial occupancy, the exact completed topology law depends on the entire history only through one scalar beta. The observable image for each possible true triple is a translated triangle. It has a sharp R* robustness boundary, sharp two- and three-truth ambiguity boundaries, and explicit observationally identical witnesses. A complete exchange theorem identifies the best and worst permutations of a prescribed list of epochs.

The audit did not locate this combined image classification or the finite-epoch ordering theorem in the listed sources or in the repository's earlier STAR and R* packages. This is a provisional novelty assessment, not a literature-completeness certificate. The broad original question remains partial.

## Limits that prevent overclaiming

- Sharpness varies the conditional root occupancy freely at fixed survival probability. A specified full demographic species-tree model can tie these quantities together.
- The number of demes is fixed between epochs; no reassignment of lineages is silently inserted at a change in rates.
- Equal-law examples concern one rooted triple, not equality of arbitrary complete many-taxon gene-tree distributions.
- The finite five-state generator is defined explicitly in Lean. A probability-space construction of the full CTMC and labelled-population lumping are standard background, not newly mechanized results.
- No finite-sample error theorem, likelihood algorithm, or minimax upper bound is asserted.
