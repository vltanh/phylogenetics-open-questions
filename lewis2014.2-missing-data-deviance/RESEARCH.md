# Selection, repository audit, and literature audit

Audit date: 29 November 2026 (user-facing date). The execution environment crossed into 30 November UTC. Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507` (`origin/main`).

## Status and exact target

**Overall: Partial. Scoped theorems: Claimed. Lean: source-reviewed, uncompiled draft.**

Target `lewis2014.2`, Lewis, Xie, Chen, Fan, Kuo (2014), *Posterior Predictive Bayesian Phylogenetic Model Selection*, *Systematic Biology* 63:309–321, [DOI 10.1093/sysbio/syt068](https://doi.org/10.1093/sysbio/syt068). The Discussion at p. 318 proposes fractional placement of incomplete sites among compatible bins or augmentation of missing nucleotides.

The package retains their categorical deviance and their 15 DNA presence bins. It solves the exact conditional computation and characterizes when the fractional shortcut equals expected loss. It distinguishes completed-data loss from an explicitly defined observed-data alternative. It does **not** assert that this choice settles statistical calibration, consistency, or every interpretation of “handle missing data.”

## Repository search before work

The parent audit enumerated every root directory across **309 fetched remote refs** and inspected the titles and bodies of **286 existing pull requests**, including closed work. No existing question directory for `yang2005.2`, `reis2011.3`, or `lewis2014.2` was found. This agent additionally searched tracked content across those refs for the three exact identifiers, excluding the catalogue files `questions.tsv` and `drafts.tsv`; there were no non-catalogue hits.

The PR snapshot was also searched for `yang2005`, `reis2011`, `lewis2014`, `Gelfand`, `Ghosh`, `Yang.*Rannala`, `Lewis.*2014`, `shrink.*prior`, and both orders of `zero`/`Hessian`: **no title/body matches**. `checks/repository-audit.json` records ref names and commits, snapshot hashes, scope, and results. These are audits of fetched history and visible PR text; unpushed/private work and undetectably renamed work are outside their scope.

Concurrent repository work already addresses `steel2007-bayesian.1` and a star-tree limiting-density question. This package does not redo that work. It does not modify the catalogue.

## Older candidates considered first

| Candidate | Literature established before this work | Remaining question and decision |
|---|---|---|
| `yang2005.2` | Yang–Rannala (2005), [DOI 10.1080/10635150590945313](https://doi.org/10.1080/10635150590945313), asks for shrinking internal-branch priors. Yang (2007), *Fair-Balance Paradox, Star-tree Paradox, and Bayesian Phylogenetics*, [DOI 10.1093/molbev/msm081](https://doi.org/10.1093/molbev/msm081), and Yang (2008), *Empirical evaluation of a prior for Bayesian phylogenetic inference*, [DOI 10.1098/rstb.2008.0164](https://doi.org/10.1098/rstb.2008.0164), develop the sequence-length mean schedule `c n^(-γ)`, including the regime `1/2 < γ < 1` and empirical choices. | A generic sequence-length shrinkage proposal would duplicate answered literature. A universally justified tree-size/information-dependent prescription and broad misspecification/boundary guarantees are not settled by those papers. Parked instead of repackaging the known schedule. |
| `reis2011.3` | dos Reis–Yang (2011), *Approximate Likelihood Calculation on a Phylogeny for Bayesian Estimation of Divergence Times*, [DOI 10.1093/molbev/msr045](https://doi.org/10.1093/molbev/msr045), discusses Hessians near zero branches. Kenney–Gu (2012), *Hessian calculation for phylogenetic likelihood based on the pruning algorithm and its applications*, [DOI 10.1515/1544-6115.1779](https://doi.org/10.1515/1544-6115.1779), analytically derives first and second derivatives, including multifurcating trees. Wang (2026), *Molecular clock dating using complex mixture models: applied to ancient symbionts*, [DOI 10.1093/molbev/msag039](https://doi.org/10.1093/molbev/msag039), provides phyloHessian for mixture-model dating. | Analytic Hessian calculation already has a strong predecessor. Accurate boundary inference and validity of a local Gaussian likelihood approximation are different issues. The 2026 implementation defaults to an outer-product-of-scores/numerical approach; it must not be described as an analytic solution of the boundary problem. Parked. |
| `lewis2014.2` | Generic minimum predictive loss, missing-data invariance concerns, and pattern-class likelihood algorithms all have antecedents below. | The exact categorical-deviance completion correction, its equality condition, a positive-tree ranking reversal, and an executable missing-site calculation form a bounded result that can be completed and reviewed. Selected with parent coordination. |

Primary source locations used for those decisions include the [Yang–Rannala author PDF](https://www.rannala.org/reprints/2005/Yang2005.pdf), [Yang 2008 full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2607411/), [Kenney–Gu PubMed record](https://pubmed.ncbi.nlm.nih.gov/23023698/), and [Wang 2026 publisher text](https://academic.oup.com/mbe/article/43/3/msag039/8489165).

## Targeted literature review

Searches used the question identifiers, original titles, author names, and combinations of “Gelfand Ghosh,” “missing data,” “fractional,” “data augmentation,” “multinomial deviance,” “phylogenetic,” “Poisson binomial,” and “pattern class probabilities.” Both search engines were used; primary publications, author copies, and source code were inspected. No dedicated later solution of the exact Lewis missing-data task was located. That is a bounded search result, not proof that no such result exists.

| Primary source | What it already answers | Relation to this package |
|---|---|---|
| Gelfand–Ghosh (1998), *Model choice: A minimum posterior predictive loss approach*, [DOI 10.1093/biomet/85.1.1](https://doi.org/10.1093/biomet/85.1.1), [author-hosted PDF](https://www.microsoft.com/en-us/research/wp-content/uploads/2017/01/gelfand_biometrika_1998.pdf) | General predictive-loss decision framework and analytic compromise. | Credited foundation. Weighted entropy/Jensen algebra is not claimed as a new general theorem. |
| Lewis et al. (2014), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3985471/) | Phylogenetic GG and CPO approaches; 15-bin DNA aggregation; explicitly raises missing-data treatment. | Exact original loss and bins retained, including an audit of software pseudocounts. |
| Daniels–Chatterjee–Wang (2012), *Bayesian Model Selection For Incomplete Data using the Posterior Predictive Distribution*, *Biometrics* 68:1055–1063, [DOI 10.1111/j.1541-0420.2012.01766.x](https://doi.org/10.1111/j.1541-0420.2012.01766.x), [author PDF](https://www.sbs.utexas.edu/mjdaniels/publications/papers/ark_paper1.pdf) | Straightforward incomplete-data predictive loss can introduce a term depending on extrapolation. Property I asks for invariance when observed-data model and prior agree. The displayed comparison uses quadratic loss. | The general warning is already answered literature. We specialize the issue to categorical deviance and provide an exact JC example and mask-matched criterion. |
| Koch–Holder (2012), *An Algorithm for Calculating the Probability of Classes of Data Patterns on a Genealogy*, [primary record](https://pubmed.ncbi.nlm.nih.gov/23868168/), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3712476/) | Dynamic programming for classes involving the state set at tips and parsimony steps, with software. | Presence-bin probabilities are not an unexplored task. We give a small subset-restricted-pruning route and assemble it with exact count-entropy calculation under missing evidence. |
| Felsenstein (1981), *Evolutionary trees from DNA sequences: A maximum likelihood approach*, [DOI 10.1007/BF01734359](https://doi.org/10.1007/BF01734359) | Ordinary tree likelihood pruning. | Cited external foundation; not re-formalized as a new result. Its restricted-leaf implementation is checked by independent full-state enumeration. |
| Lewis et al. (2015), *Phycas: Software for Bayesian Phylogenetic Analysis*, [DOI 10.1093/sysbio/syu132](https://doi.org/10.1093/sysbio/syu132) | Phycas software and context. | Actual source inspection below determines the current audited formula; publication alone is not treated as evidence about every implementation detail. |

The novelty claim is deliberately narrow: an explicit and verified-draft assembly for the original missing-data deviance problem, an exact “fractional iff deterministic histogram” criterion, both raw and actual-software scoring conventions, correct handling of posterior dependence, and a certified positive-branch ranking witness. Subset inversion, convolution, convexity, and the general extrapolation warning are established tools.

## Phycas source audit

Inspected public repository `plewis/phycas` at commit `9f5a4d9b2342dab907d14a46eb91f92ad80a5605`:

- [`src/cpp/sim_data.cpp`](https://github.com/plewis/phycas/blob/9f5a4d9b2342dab907d14a46eb91f92ad80a5605/src/cpp/sim_data.cpp): `buildBinVector` counts known states and does not implement posterior fractional allocation or augmentation. The associated comments explicitly warn about missing data. `calctBinned` adds `ε=1/B`, divides count entropy by `n+1`, and subtracts `log(n+1)`; `B` can be 7 or 15.
- [`src/python/commands/GGImpl.py`](https://github.com/plewis/phycas/blob/9f5a4d9b2342dab907d14a46eb91f92ad80a5605/src/python/commands/GGImpl.py): `ggCalculate` uses `2*n`, a predictive entropy penalty, and the weighted compromise histogram. Combining these terms gives our `c=2*n/(n+1), ε=1/B` convention exactly.

The reference implementation uses the 15-bin convention from the target. It does not silently replace the actual Phycas score by raw deviance. The one-site ranking witness is established for both conventions.

## What remains open

1. Which missing-data decision target best serves phylogenetic model selection, and what calibration or consistency guarantee should it satisfy?
2. How should observation-process modeling enter under nonignorable missingness or informative ambiguity?
3. How should the count computation extend when sites remain dependent conditional on posterior parameters?
4. How can stabilized/accelerated numerical implementations make exact count-entropy calculations practical for very long alignments?
5. Lean compilation, Comparator/Nanoda execution, and independent mathematical review remain needed before any formal-certification claim.

The ZIP is ready as a reviewable submission bundle. No submission, acceptance, or external endorsement is asserted.
