# Selection, prior work, and research record

Date: November 29, 2026 (user timezone). Catalogue question: `roch2012.5`.

## Why this question

The requested category contains many old questions with later partial or complete answers. The five Roch (2012) rows were compared with the original paper and later work. This question offers an explicit class extension of an existing exact large-deviation analysis. The neighboring sequence-error questions `.1` and `.2` require a new observation model; the multiple-allele direction `.3` overlaps prior repository GLASS sampling work; `.4` concerns molecular-clock removal and has substantial later literature. None was relabeled as solved or used to create a duplicate package.

The selected contribution is a population-ratio characterization, explicit finite-length certificates, and an actual evaluator, rather than a generic conditional concentration bound. The full catalogue row remains Partial because its larger-taxon part is not answered.

## Repository audit

The parent audit checked main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, 308 remote branches, and 286 PR descriptions. Full text searches across remote branch Markdown, TeX and Lean sources returned no `roch2012.1`–`roch2012.5` hit. The compact PR inventory also had no Roch-2012 row match.

Relevant earlier work inspected and excluded:

- PR #47, `glass.1-finite-sampling-design`: exact finite GLASS analysis with arbitrary finite allele counts. This work changes a different aspect of the model and does not contain the present STEAC population-size phase.
- Prior `heled2012.2` population calibration and `degnan2005.2` pair-rate-kernel packages: distinct statistical functionals/models.
- The earlier `roch2015` concatenation and sample-complexity work: different inference objectives and observation regimes.

This records the checked snapshot. Concurrent future contributions may require a renewed overlap check before merging.

## Primary literature

1. **Roch (2013), preprint 2012**. *An analytical comparison of multilocus methods under the multispecies coalescent: the three-taxon case*. PSB, 297–306. [DOI](https://doi.org/10.1142/9789814447973_0029), [original full PDF](https://psb.stanford.edu/psb-online/proceedings/psb13/roch.pdf), [arXiv](https://arxiv.org/abs/1207.4074). The source analyzes constant population size, gives the STEAC MGF and plurality exponent, and explicitly calls for varying population sizes. Our formula reduces to the source exactly at equal rates.
2. **Liu, Yu, Pearl and Edwards (2009)**. *Estimating species phylogenies using coalescence times among sequences*. Systematic Biology 58, 468–477. [DOI](https://doi.org/10.1093/sysbio/syp031). Source of STEAC and STAR, not a new algorithm attribution here.
3. **Helmkamp, Jewett and Rosenberg (2012)**. *Improvements to a class of distance matrix methods for inferring species trees from gene trees*. Journal of Computational Biology 19, 632–649. [DOI](https://doi.org/10.1089/cmb.2012.0042), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3400268/). Bias correction and the iSTEAC/iMAC framework, not the population-ratio error-exponent phase.
4. **DeGiorgio and Rosenberg (2016)**. *Consistency and inconsistency of consensus methods for inferring species trees from gene trees in the presence of ancestral population structure*. Theoretical Population Biology 110, 12–24. [DOI](https://doi.org/10.1016/j.tpb.2016.02.002), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4947426/). Ancestral deme structure and inconsistency are distinct from arbitrary sizes of unstructured populations. Our STEAC estimator stays consistent throughout the positive-rate class.
5. **Dasarathy, Mossel, Nowak and Roch (2022)**. *A stochastic Farris transform for genetic data under the multispecies coalescent with applications to data requirements*. [DOI](https://doi.org/10.1007/s00285-022-01731-5). Nonclock sequence-level sample-complexity and identifiability; substantial progress on neighboring questions, not this exact decay-rate comparison.
6. **Aliatimis et al. (2026)**. *Covariance decomposition for distance based species tree estimation*. [DOI](https://doi.org/10.1186/s12859-026-06495-z). Separates coalescent/substitutional variance and discusses STEAC versus METAL under estimated gene trees. Its sequence-noise question is not settled by the present perfect-genealogy analysis.

Searches included combinations of STEAC, population sizes, varying populations, ancestral size, decay rate, exponent, large deviations, and Roch. No source establishing this threshold or exact reversal witness was found. That is a bounded research audit, not an exhaustive novelty certification.

## Established result and route

Condition on an internal coalescence versus entry of three lineages into the root. The random contrast has an explicit mixture of a truncated exponential contribution, a positive exponential, a negative exponential and an atom at zero. This yields a literal MGF with a removable singularity.

The key proof uses finite certificates instead of difficult boundary-optimizer asymptotics:

- Below ratio two, the rational tilt `2 theta/(theta+2)` has two exponentially shrinking terms relative to the plurality square-root scale.
- Above ratio two, every tilt has at least a fixed fraction of the root-tail scale, which eventually exceeds the plurality scale.
- At equality, a tilt `1-1/(64x)` gives a strict gap with explicit elementary exponential bounds.
- At ratio `201/100`, an exact witness at `x=8` wins for STEAC before the uniform eventual loss applies.

The final result is Partial for the catalogue row and Claimed in this precise model. It does not establish a unique crossover, ordering at every finite branch length, finite-locus dominance, or a new maximum-likelihood equivalence.

## Review and remaining gates

The parent agent independently checked the conditional-law formula, the phase constants, equality argument and exact interior witness. Source review repaired concrete Lean issues involving positivity side conditions, exponential-negation normalization, rational simplification, and multiplication of inequalities.

Remaining gates are Lean elaboration/kernel checking and an independent expert review of the model-to-large-deviation interpretation and novelty. The canonical scalar mathematical statements have complete source drafts, so no main phase conclusion is supplied as an assumption. The probability-space construction, generic Cramér theorem and software refinement remain explicitly outside the Palomar targets.
