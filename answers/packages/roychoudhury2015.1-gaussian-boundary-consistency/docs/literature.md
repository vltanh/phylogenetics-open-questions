# Literature and model

## Catalogue source

Arindam RoyChoudhury, Amy Willis and John Bunge, *Consistency of a phylogenetic tree maximum likelihood estimator*, Journal of Statistical Planning and Inference 161 (2015), 73–80. [DOI](https://doi.org/10.1016/j.jspi.2015.01.001)

Equation (2) models independent observations as Gaussian vectors with mean `κ · 1` and Brownian covariance. Section 4 defines the parameter space with nonnegative internal lengths in BHV tree space, strictly positive pendant lengths, a nonnegative root stem, and real `κ`. The metric in (3) adds BHV geodesic distance to Euclidean distance on the remaining coordinates. Theorem 1 in Section 5 proves strong consistency with a fixed positive lower bound on covariance determinants. Section 6 asks whether a different argument can remove that bound.

## Linear Gaussian covariance models

Piotr Zwiernik, Caroline Uhler and Donald Richards, *Maximum likelihood estimation for linear Gaussian covariance models*, JRSS B 79 (2017), 1269–1292. [DOI](https://doi.org/10.1111/rssb.12217), [author preprint](https://arxiv.org/abs/1408.5604)

Section 1 treats positive-definite matrices in a linear covariance family and an unrestricted mean. Section 2 gives the Brownian clade formula with a root stem and discusses optimization for a given topology. Section 3 develops high-probability guarantees for convex regions of the likelihood. The certificate here controls arbitrary mean constraints and nonconvex covariance families.

## Structural and analytic background

- P. Buneman, *The recovery of trees from measures of dissimilarity*, Mathematics in the Archaeological and Historical Sciences (1971), 387–395. Additive-tree reconstruction gives the graph identification used to interpret root-augmented distances. [Institutional record](https://www.research.ed.ac.uk/en/publications/the-recovery-of-trees-from-measures-of-dissimilarity/)
- The strong law for first and second moments and openness of the positive-definite cone give the almost-sure moment inputs and eventual positive definiteness for iid Gaussian observations. The Lean theorem takes the moment-convergence events as hypotheses.
- Mathlib supplies matrix spectral theory, positive square roots, inverse continuity, compact finite intervals and real analysis. [Pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8)
