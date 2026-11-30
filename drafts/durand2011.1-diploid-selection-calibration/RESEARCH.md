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

## November 30 continuation: the actual finite-sample ratio

The original package carefully analyzed `D*`, a ratio of expected counts. That did not resolve the authors' specific concern about few observed loci. The extension therefore studies the full sampled ratio, including uninformative outcomes and conditioning on a positive random denominator.

A fresh all-ref directory audit covered **402 refs**. Its `durand2011.1` entry contained only `durand2011.1-diploid-selection-calibration` on the branch of this PR; `durand2011.2` had no directory. The present extension belongs to the existing question/PR rather than a new package. The earlier literature-only screen remains disclosed above.

### Additional primary sources checked

6. **Soraggi, Wiuf, Albrechtsen (2018)**, [10.1534/g3.117.300192](https://doi.org/10.1534/g3.117.300192), [primary article](https://academic.oup.com/g3journal/article/8/2/551/6028151). The paper develops low-coverage D inference and proves normal convergence for sums of independent, nonidentically distributed locus contributions. This is an asymptotic treatment; the inspected results do not give the exact conditional finite ratio law or the common-overdominance sign-reversal family here.
7. **Mughal, DeGiorgio (2022)**, [10.1093/genetics/iyab090](https://doi.org/10.1093/genetics/iyab090), [corrected primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8733448/). Proposition 16 explicitly assumes that the mean of the D ratio is well approximated by the ratio of means when calling it approximately unbiased. Their framework addresses related/inbred individuals. The present exact conditional calculation does not use that approximation. The publisher's [erratum](https://doi.org/10.1093/genetics/iyab128) states that an incorrect manuscript was initially published through production error; the inspected current text is the corrected article.
8. **Lin, Wang, Hong (2023)**, [10.1007/s00180-022-01299-0](https://doi.org/10.1007/s00180-022-01299-0), and the authors' [PoissonMultinomial package](https://cran.r-project.org/web/packages/PoissonMultinomial/index.html). Exact computation of heterogeneous categorical count distributions is established. We explicitly credit this background and do **not** claim the product generating function or elementary convolution to be a new general probability algorithm. The package's rational DP is a transparent specialization that supplies exact selection-model tails.
9. **Aubry, Francesiaz, Guillemain (2024)**, [10.1016/j.ecolmodel.2024.110707](https://doi.org/10.1016/j.ecolmodel.2024.110707), [primary article](https://www.sciencedirect.com/science/article/pii/S0304380024000954). This work treats preferential sampling through Poisson/conditional-Poisson designs and explains sample-mean bias using sampling propensities. Unequal-inclusion ratio bias is therefore established general background. We do not claim the general fact that a random denominator creates bias, or claim priority for survey-sampling identities. The proposed result is the exact decomposition specialized to selected ABBA/BABA outcomes and its concrete biological consequences.
10. **Smith, Szpiech (2026)**, [10.1093/molbev/msag280](https://doi.org/10.1093/molbev/msag280), [primary article](https://academic.oup.com/mbe/article/43/11/msag280/9089828). Published in November 2026, this paper develops a rarefaction statistic for local introgression and assesses inference with simulations and block bootstrap. Its statistic `D*` is a different estimator; the manuscript's `D_*` denotes only a ratio of expected ABBA/BABA counts. The inspected method and definition do not supply the finite-ratio expectation or selection family developed here.

Additional queries included “D statistic finite sample denominator selection,” “ABBA BABA sign reversal selection,” “Poisson sampling ratio estimator exact expectation,” “sample mean Poisson sampling expectation bias,” and exact titles of the above papers. Both search engines were used. The source review supports a bounded novelty assessment, not exhaustive historical priority.

### Exact new conclusions

For each supplied independent locus, let `t_i=A_i+B_i`, `d_i=(A_i−B_i)/t_i`, and `e_i=E[1/(1+M_{−i})]`. The conditional mean is `μ=Σ t_i d_i e_i / Z`, where `Z=P(M>0)=Σ t_i e_i`. Its difference from `D*` has an exact pairwise decomposition with strictly positive kernel `κ_ij=E[1/((1+K_ij)(2+K_ij))]`:

`μ−D* = Σ_{i<j} t_i t_j (d_i−d_j)(t_i−t_j) κ_ij / (T Z)`.

For a common positive diploid fitness triple, `d_i−d_j` is exactly `2(ab−h²)(x_i−x_j)/(s_i s_j)`, where `s_i=u(x_i)+v(x_i)>0`. This determines the bias sign from dominance and the actual frequency/informativeness ordering, and permits cancellation across pairs. Common conditional contrasts make the mean exact at any number of loci.

The biological reversal uses common fitnesses `(1,2,1)`, initial sister frequencies `1/10,7/10`, and a common third-population frequency `z`. For **every** `52/189<z≤1`, `D*=13/4695>0` but `E[Dhat|M>0]<0`. At the interior point `z=9/10`, the latter is `−1181/162285`. The reversal therefore does not rely on setting the third-population frequency to a boundary or tuning it separately by locus. Exact independent ternary enumeration verifies the example and the broader law.

### Precise closure barrier

The complete independent-locus sampling law is now determined for the supplied deterministic viability model, with arbitrary dominance and heterogeneous locus parameters. A stronger answer to the original general selection question requires specifying and deriving the joint biological law that generates the frequencies or genealogies: selection histories, population sizes and drift, linkage, and ascertainment. Those inputs are not identifiable from one D ratio and are not supplied by the question. Integrating a new selected coalescent or linked Wright–Fisher model would be a separate research project, not an omitted algebraic step in the count calculation. This package remains Partial and does not present the bounded-model closure as a general selection-versus-migration test.
