# Repository and literature audit

This literature audit concerns selection in `durand2011.1`.

## Primary literature

1. **Durand, Patterson, Reich, Slatkin (2011)**, [10.1093/molbev/msr048](https://doi.org/10.1093/molbev/msr048). Original “Effect of Natural Selection,” p. 2250, read from the [author-hosted PDF](https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/2011_MBE_Durand_D_Statistics_0.pdf). The authors already explain the possible confounding mechanism and ask for its exact effect.
2. **He, Chen, Zhu (2026; online 2025)**, [10.1093/sysbio/syaf085](https://doi.org/10.1093/sysbio/syaf085), [PubMed](https://pubmed.ncbi.nlm.nih.gov/41334813/). Primary article text and Figure 4 discussion show D-statistic bias under purifying selection and population-size differences. This already answers the broad qualitative question “can selection bias D?” It does not state the fixed-fitness, arbitrary-frequency-spectrum interval or the multiplicative-selection D characterization used here.
3. **Lachance (2009)**, [10.1186/1297-9686-41-15](https://doi.org/10.1186/1297-9686-41-15), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2660905/). The diploid viability model and the classical multiplicative-fitness condition `h²=ab` are established background. They are not new claims of this package.
4. **Martin, Davey, Jiggins (2015)**, [10.1093/molbev/msu269](https://doi.org/10.1093/molbev/msu269). Local-window limitations and dependence of D on parameters other than introgression are known.
5. **Theunert, Slatkin (2017)**, [10.1093/gbe/evx018](https://doi.org/10.1093/gbe/evx018), and **Lohse, Frantz (2014)**, [primary paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC3982695/), already develop ways to distinguish specified ancestral-structure and admixture models. This is why `durand2011.2` was not chosen as an untouched general-statistic problem.

Searches used both search engines and included the original titles; “D statistic natural selection”; “Patterson D statistic selection false positives”; “ABBA BABA fitnesses”; “D statistic viability selection”; “Patterson multiplicative fitness”; and “D statistic dominance”. Search results support a bounded novelty screen, not proof that the derived characterization has never appeared.

## Proposed extension

The calibration gives the exact attainable interval of the D contrast under arbitrary positive diploid viability fitnesses and arbitrary finite frequency spectra, with the if-and-only-if spectrum-independent calibration. It extends to every finite sequence of time-varying multiplicative-selection episodes and supplies a model-based inverse correction and exact ordered informative-outcome likelihood.

The two-sister model classifies arbitrary positive one-episode fitness triples in both sisters: spectrum independence occurs exactly for proportional triples or for two multiplicative triples. Three interior-frequency odds comparisons certify the property. This is a D-specific algebraic classification; the viability model and multiplicative-fitness condition themselves are classical.

## Finite-sample ratio

The population contrast `D*` divides the expected difference by the expected total. With few observed loci, the random denominator changes the conditional expectation. The finite experiment retains uninformative outcomes and conditions on a positive denominator.

### Additional primary sources checked

6. **Soraggi, Wiuf, Albrechtsen (2018)**, [10.1534/g3.117.300192](https://doi.org/10.1534/g3.117.300192), [primary article](https://academic.oup.com/g3journal/article/8/2/551/6028151). The paper develops low-coverage D inference and proves normal convergence for sums of independent, nonidentically distributed locus contributions. This is an asymptotic treatment; the inspected results do not give the exact conditional finite ratio law or the common-overdominance sign-reversal family here.
7. **Mughal, DeGiorgio (2022)**, [10.1093/genetics/iyab090](https://doi.org/10.1093/genetics/iyab090), [corrected primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8733448/). Proposition 16 explicitly assumes that the mean of the D ratio is well approximated by the ratio of means when calling it approximately unbiased. Their framework addresses related/inbred individuals. The present exact conditional calculation does not use that approximation. The publisher's [erratum](https://doi.org/10.1093/genetics/iyab128) states that an incorrect manuscript was initially published through production error; the inspected current text is the corrected article.
8. **Lin, Wang, Hong (2023)**, [10.1007/s00180-022-01299-0](https://doi.org/10.1007/s00180-022-01299-0), and the authors' [PoissonMultinomial package](https://cran.r-project.org/web/packages/PoissonMultinomial/index.html). Exact computation of heterogeneous categorical count distributions is established. We explicitly credit this background and do **not** claim the product generating function or elementary convolution to be a new general probability algorithm. The package's rational DP is a transparent specialization that supplies exact selection-model tails.
9. **Aubry, Francesiaz, Guillemain (2024)**, [10.1016/j.ecolmodel.2024.110707](https://doi.org/10.1016/j.ecolmodel.2024.110707), [primary article](https://www.sciencedirect.com/science/article/pii/S0304380024000954). This work treats preferential sampling through Poisson/conditional-Poisson designs and explains sample-mean bias using sampling propensities. Unequal-inclusion ratio bias is therefore established general background. We do not claim the general fact that a random denominator creates bias, or claim priority for survey-sampling identities. The proposed result is the exact decomposition specialized to selected ABBA/BABA outcomes and its concrete biological consequences.
10. **Smith, Szpiech (2026)**, [10.1093/molbev/msag280](https://doi.org/10.1093/molbev/msag280), [primary article](https://academic.oup.com/mbe/article/43/11/msag280/9089828). Published in November 2026, this paper develops a rarefaction statistic for local introgression and assesses inference with simulations and block bootstrap. Its statistic `D*` is a different estimator; the manuscript's `D_*` denotes only a ratio of expected ABBA/BABA counts. The inspected method and definition do not supply the finite-ratio expectation or selection family developed here.

Additional queries included “D statistic finite sample denominator selection,” “ABBA BABA sign reversal selection,” “Poisson sampling ratio estimator exact expectation,” “sample mean Poisson sampling expectation bias,” and exact titles of the above papers. Both search engines were used. The source review supports a bounded novelty assessment, not exhaustive historical priority.

### Bias formula and sign reversal

For each supplied independent locus, let `t_i=A_i+B_i`, `d_i=(A_i−B_i)/t_i`, and `e_i=E[1/(1+M_{−i})]`. The conditional mean is `μ=Σ t_i d_i e_i / Z`, where `Z=P(M>0)=Σ t_i e_i`. Its difference from `D*` has an exact pairwise decomposition with strictly positive kernel `κ_ij=E[1/((1+K_ij)(2+K_ij))]`:

`μ−D* = Σ_{i<j} t_i t_j (d_i−d_j)(t_i−t_j) κ_ij / (T Z)`.

For a common positive diploid fitness triple, `d_i−d_j` is exactly `2(ab−h²)(x_i−x_j)/(s_i s_j)`, where `s_i=u(x_i)+v(x_i)>0`. This determines the bias sign from dominance and the actual frequency/informativeness ordering, and permits cancellation across pairs. Common conditional contrasts make the mean exact at any number of loci.

The biological reversal uses common fitnesses `(1,2,1)`, initial sister frequencies `1/10,7/10`, and a common third-population frequency `z`. For **every** `52/189<z≤1`, `D*=13/4695>0` but `E[Dhat|M>0]<0`. At the interior point `z=9/10`, the latter is `−1181/162285`. The reversal therefore does not rely on setting the third-population frequency to a boundary or tuning it separately by locus. Exact independent ternary enumeration verifies the example and the broader law.

### Biological scope

The exact contrast and conditional count law assume deterministic viability selection with common initial sister frequencies and independent loci. Linkage, drift and selected genealogies remain open.
