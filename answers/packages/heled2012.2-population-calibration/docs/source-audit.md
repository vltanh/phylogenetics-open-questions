# Sources, selection, novelty boundary, and remaining work

Audit date: 29–30 November 2026. Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection and duplicate-work filter

The [catalogue](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv) labels `heled2012.2` as a question about heterogeneous effective population sizes: whether the constant population size giving the same average sequence dissimilarity is close to the average in logarithmic space. Its 2012 origin, a precise two-lineage response calculation, and a direct practical calibration formula made it a suitable short route.

The previous-directory index covering repository PRs 5–104 contains `heled2012.1` (the birth–death/diversity extension, PR25) but no `heled2012.2` directory. We did not redo the birth–death result. This repository check is a duplicate-work filter, not evidence that no external researcher has considered the present identities.

The fallback `mehta2016.2` was rejected as already treated: Mehta, Steel and Rosenberg, “The Probability of Joint Monophyly of Samples of Gene Lineages for All Species in an Arbitrary Species Tree,” *Journal of Computational Biology* (2022), [doi:10.1089/cmb.2021.0647](https://doi.org/10.1089/cmb.2021.0647), gives arbitrary-species-tree and arbitrary-group results. The [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9464369/) was inspected. No new directory or claim is made for that problem.

## Original-source access and model convention

1. Joseph Heled, “Sequence diversity under the multispecies coalescent with Yule process and constant population size,” *Theoretical Population Biology* 81(2) (2012), 97–101, [doi:10.1016/j.tpb.2011.12.007](https://doi.org/10.1016/j.tpb.2011.12.007). The [PubMed record](https://pubmed.ncbi.nlm.nih.gov/22210390/) was retrieved. Publisher full-text retrieval returned access errors; the final Section 2.2 was **not inspected**.
2. Joseph Heled, “Average sequence dissimilarity under simple multi-species coalescent,” [arXiv:1104.0727v1](https://arxiv.org/abs/1104.0727), 2011. The four-page [PDF](https://arxiv.org/pdf/1104.0727) was downloaded and read. It supplies the constant population size, coalescent pair rate `1/N`, JC dissimilarity `3(1−exp(−8μt/3))/4`, and Yule-tree formulas. It does not contain the final paper's Section 2.2. No final-section hypotheses are silently imported from this earlier version.

Under the preprint's uniform stem-origin prior conditioned on two extant Yule species, the split/root age has density `2λ exp(−2λt)`. Thus this package uses arbitrary `r > 0` in every statement and identifies `r = 2λ` only for that inspected convention. Replacing it by `λ` would change the within-species calibration and is not done here.

The new varying-population model is explicitly **assumed**, not attributed to uninspected text: branch sizes are independent and identically distributed from a positive finite law; the split age is independent of those sizes; the ancestral/root population size remains constant above the root. These assumptions are essential to the product of expectations in the covariance calculation.

## Model-to-kernel bridge

Given terminal size `a`, ancestral size `b`, and split age `d`, integrating the coalescent time gives the within-species Laplace transform

`[1 − exp(−(s + 1/a)d)]/(1 + sa) + exp(−(s + 1/a)d)/(1 + sb)`.

For `D ~ Exp(r)`, the expected survival factor is `r/(r+s+1/a) = ra/(1+(r+s)a)`. Averaging independent branch sizes gives exactly `within` in `Defs.lean`. For one sample from each species, the root waiting transform is independent of `D`, giving `r/(r+s) * response`. JC ASD is the affine transform `3(1−L)/4` of either Laplace transform. These elementary integrations were manually derived and independently checked; the Lean draft begins with the resulting explicit finite kernels and does **not** formalize this stochastic bridge.

## Closely related work and novelty limits

Geno Guerra and Rasmus Nielsen, “Covariance of pairwise differences on a multi-species coalescent tree and implications for FST,” *Philosophical Transactions of the Royal Society B* 377 (2022), 20200415, [doi:10.1098/rstb.2020.0415](https://doi.org/10.1098/rstb.2020.0415), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9014196/), develops exact means and covariances for piecewise constant population histories and implements them in STCov. Those deterministic calculations are credited as background. We deliberately do not present generic arbitrary-path recursion as a new algorithm.

The averaging identity itself is classical in character: `M_s` is a shifted harmonic-mean transform, and strict monotonicity follows from a square covariance identity. The intended contribution is the sharply stated consequence for **random branch-law calibration**: exact within/between incompatibility for every nonconstant finite law, its exact positive gap, the rate-dependent correction, and fixed-rate two-point limits on a geometric replacement. We claim neither a new general inequality about means nor priority for elementary rational algebra.

Searches used the article title, “Heled effective population geometric mean,” “average sequence dissimilarity variable population size,” “multispecies coalescent heterogeneous population sizes,” and references concerning exact coalescent pairwise means. No retrieved primary source supplied this exact finite-law calibration characterization. That negative search result is provisional, not an exhaustive novelty certificate. The unavailable final Section 2.2 and a specialist literature review are the main remaining source risks.

## What is established and what remains open

Established, subject to the stated uncompiled-draft status: six numbered propositions/theorems about explicit finite kernels, with 21 matching Lean targets, independent exact-rational checks, and a linear-arithmetic-time calculator. The quantifier in the no-uniform-factor statement is explicit: for every real bound `B`, the construction chooses `x = 3(|B|+1)` and produces two laws whose respective ratios exceed `B` at the same fixed mutation scale.

Still open in this package:

- The interpretation, simulation convention, and intended quantitative meaning of “close” in the final original Section 2.2.
- Any approximation guarantee for a specified bounded parameter range, variance bound, or continuous population law.
- Dependence among branch population sizes, dependence on speciation times, or continuous changes within branches.
- A characterization covering arbitrary species counts and general Yule/birth–death trees.
- Formalization of the probability-space and JC integration bridge.
- Lean elaboration/kernel verification, actual axiom extraction, Comparator/NanoDa execution, and Palomar review.

The catalogue question should remain **partial**. No author's endorsement or contact is claimed; no messages were sent to external researchers.
