# Literature and source audit

**Question status: Partial.** Sources checked 29 November 2026. A search cannot establish absence of all prior work.

## Catalogue source

- Arindam RoyChoudhury, Amy Willis, John Bunge, *Consistency of a phylogenetic tree maximum likelihood estimator*, Journal of Statistical Planning and Inference 161 (2015), 73–80, [DOI](https://doi.org/10.1016/j.jspi.2015.01.001).
- Exact row: `roychoudhury2015.1`, Section 6, page 7: remove the lower determinant bound by an approach other than Wald's sufficient conditions.
- [Publisher preview](https://www.sciencedirect.com/science/article/abs/pii/S0378375815000038) confirms Gaussian numeric observations under genetic Brownian motion and a fixed positive determinant restriction. The complete density, the definition of `κ`, and all metric conventions were not available in the accessible text.
- The [author publication page](https://faculty.washington.edu/adwillis/researchPage/researchPageAll.shtml) links to the publisher. Searches of the current lab page, author pages, and Cornell thesis references did not supply the complete article. No credentials or paywall access were bypassed.
- [arXiv:1405.0760](https://arxiv.org/abs/1405.0760) is a different, single-author 2014 discussion of consistency proofs. It is not used as a substitute for the 2015 model definition.

## Closest primary prior work

Piotr Zwiernik, Caroline Uhler, Donald Richards, *Maximum likelihood estimation for linear Gaussian covariance models*, JRSS B 79 (2017), 1269–1292, [DOI](https://doi.org/10.1111/rssb.12217), [full author preprint, arXiv:1408.5604v2](https://arxiv.org/pdf/1408.5604).

The full preprint was inspected. Section 1 allows unrestricted positive-definite covariance matrices in a given linear covariance family and estimates an unrestricted mean by the sample mean. Section 2 explicitly gives the Brownian clade formula and includes a root stem. Its structural optimization discussion assumes the tree structure is given. Section 3 develops high-probability convex-region guarantees. This is substantial prior Gaussian/Brownian likelihood work and is credited throughout. The present contribution is not a claim that Gaussian likelihood geometry, consistency principles, or determinant-free covariance domains are new.

The explicit direct certificate here handles arbitrary candidate means, arbitrary nonconvex feasible covariance/mean families containing the truth, and finite unions of clade cones. The inspected prior article does not establish the exact unknown-tree catalogue question or identify the missing `κ` from the original source. No blanket novelty claim is made.

## Structural and analytic background

- P. Buneman (1971), *The recovery of trees from measures of dissimilarity*, Mathematics in the Archaeological and Historical Sciences, 387–395. [Author institutional record](https://www.research.ed.ac.uk/en/publications/the-recovery-of-trees-from-measures-of-dissimilarity/). Classical additive-tree reconstruction is cited as a graph-theoretic interface, not reimplemented in this Lean draft.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) supplies matrix spectral theory, positive square roots and their continuity, inverse continuity, compact finite intervals, and elementary real analysis. Exact inspected files are listed in `verification.md`.
- The ordinary strong law for first and second moments and openness of the positive-definite cone are explicit background for the iid Gaussian application. The submitted a.e. theorem assumes the moment-convergence events and then proves estimator convergence.

## Queries used

Exact title; exact title plus determinant, consistency, or κ; RoyChoudhury plus determinant; Gaussian tree covariance maximum likelihood consistency determinant lower bound; Brownian motion tree maximum likelihood consistency; exact Zwiernik–Uhler–Richards title plus consistency/existence. Primary-source results were checked; no identified exact prior solution is asserted absent merely because it was not found.
