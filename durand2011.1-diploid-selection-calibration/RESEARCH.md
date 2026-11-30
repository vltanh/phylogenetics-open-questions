# Repository and literature audit

Question: **durand2011.1**. Status: **Partial**. Audit date: November 29, 2026.

## Repository

Baseline main: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The initial clone exposed 308 remote refs. Main, top-level paths on all refs, branch names, commit subjects, and a later all-ref text search were checked. No `durand2011.*` theorem directory was found. A literature-only screen occurs at:

`origin/research/kolbow2026-shared-quartet-dp-20261129:kolbow2026.1-shared-quartet-dp/RESEARCH.md`

It notes later selection-bias work and chooses another question; it contains no original attempt at the viability-selection classification developed here. The present package does not claim that the question was never mentioned. `durand2011.2` was separately excluded in prior Yang-package literature notes.

## Primary literature

1. **Durand, Patterson, Reich, Slatkin (2011)**, [10.1093/molbev/msr048](https://doi.org/10.1093/molbev/msr048). Original “Effect of Natural Selection,” p. 2250, read from the [author-hosted PDF](https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/2011_MBE_Durand_D_Statistics_0.pdf). The authors already explain the possible confounding mechanism and ask for its exact effect.
2. **He, Chen, Zhu (2026; online 2025)**, [10.1093/sysbio/syaf085](https://doi.org/10.1093/sysbio/syaf085), [PubMed](https://pubmed.ncbi.nlm.nih.gov/41334813/). Primary article text and Figure 4 discussion show D-statistic bias under purifying selection and population-size differences. This already answers the broad qualitative question “can selection bias D?” It does not state the fixed-fitness, arbitrary-frequency-spectrum interval or the multiplicative-selection D characterization used here.
3. **Lachance (2009)**, [10.1186/1297-9686-41-15](https://doi.org/10.1186/1297-9686-41-15), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2660905/). The diploid viability model and the classical multiplicative-fitness condition `h²=ab` are established background. They are not new claims of this package.
4. **Martin, Davey, Jiggins (2015)**, [10.1093/molbev/msu269](https://doi.org/10.1093/molbev/msu269). Local-window limitations and dependence of D on parameters other than introgression are known.
5. **Theunert, Slatkin (2017)**, [10.1093/gbe/evx018](https://doi.org/10.1093/gbe/evx018), and **Lohse, Frantz (2014)**, [primary paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC3982695/), already develop ways to distinguish specified ancestral-structure and admixture models. This is why `durand2011.2` was not chosen as an untouched general-statistic problem.

Searches used both search engines and included the original titles; “D statistic natural selection”; “Patterson D statistic selection false positives”; “ABBA BABA fitnesses”; “D statistic viability selection”; “Patterson multiplicative fitness”; and “D statistic dominance”. Search results support a bounded novelty screen, not proof that the derived characterization has never appeared.

## Proposed extension

The new draft result is the exact attainable interval of the D contrast under arbitrary positive diploid viability fitnesses and arbitrary finite frequency spectra, with the if-and-only-if spectrum-independent calibration. It extends to every finite sequence of time-varying multiplicative-selection episodes and supplies a model-based inverse correction and exact ordered informative-outcome likelihood.

A final extension classifies arbitrary positive one-episode fitness triples in both sisters: spectrum independence occurs exactly for proportional triples or for two multiplicative triples. Three interior-frequency odds comparisons certify the property. This is a D-specific algebraic classification; the viability model and multiplicative-fitness condition themselves are classical.

## Stopping boundary

No attempt is made to turn this into a universal selection test. Drift, selected genealogies, linkage, and estimation of unknown fitnesses require further theory. The full catalogue question remains Partial. Finite rational verification supports, but does not replace, the general algebraic proofs and future Lean kernel checking.
