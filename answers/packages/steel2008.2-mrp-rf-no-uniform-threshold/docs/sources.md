# Source and novelty audit

Accessed 29 November 2026. This is a targeted audit, not an exhaustive novelty certification.

## Original question

Steel and Rodrigo (2008), *Maximum Likelihood Supertrees*, Systematic Biology 57:243–250.

- DOI: https://doi.org/10.1080/10635150802033014
- Author-hosted primary PDF, opened and read: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mlsuper.pdf
- Model (1), p.244: exponential probability over all fully resolved trees, using a specified tree metric.
- Theorem 4 and following remarks, p.246: small-positive-β inconsistency and the taxon-uniform threshold question.
- Appendix, pp.249–250: loss is the sum of ordinary binary-character parsimony scores over source splits; proof uses continuity from uniform input.

The package uses ordinary unnormalized symmetric-difference RF distance, so q=exp(2β). Half-RF uses q=exp(β). No varying metric scale is used in the main conclusion.

## Necessary subsequent correction and combinatorial background

Bryant and Steel (2009), *Computing the Distribution of a Tree Metric*, IEEE/ACM TCBB 6:420–426.

- DOI: https://doi.org/10.1109/TCBB.2009.32
- Primary repository: https://ir.canterbury.ac.nz/items/0a1e98f3-b4b9-4209-bc93-2dc0cb11d21d
- Full primary manuscript: https://ir.canterbury.ac.nz/server/api/core/bitstreams/e9ad7529-3349-4049-b678-fd77ccb3a8c0/content
- arXiv: https://arxiv.org/abs/0810.0868
- Establishes RF distance-count algorithms and Poisson approximation, and points out that the exponential normalizer depends on generating-tree shape.

Our normalizer keeps this dependence. The new proof uses the elementary refinement-count expansion directly and proves its required uniform moment bound; it does not infer convergence of exponential moments merely from a total-variation Poisson approximation.

## Shape bias

Kupczok (2011), *Consequences of Different Null Models on the Tree Shape Bias of Supertree Methods*, Systematic Biology 60:218–225.

- DOI: https://doi.org/10.1093/sysbio/syq086
- Primary publisher: https://academic.oup.com/sysbio/article/60/2/218/2461741
- Indexed paper preview used to locate and check the source: https://paperity.org/p/93419249/consequences-of-different-null-models-on-the-tree-shape-bias-of-supertree-methods
- Distinguishes uniform tree (PDA) and uniform split (PDS) null models; balanced-shape preference under suitable null models is prior work.

The six-taxon uniform totals were recomputed independently: 627 on the caterpillar, 621 on the three-cherry tree, over all 105 inputs. This corrects the named direction in the original continuity proof; its existence result survives. We make no novelty claim for null-model shape bias.

## Newer work checked

- Akanni et al. (2015), *Implementing and testing Bayesian and maximum-likelihood supertree methods in phylogenetics*: https://pmc.ncbi.nlm.nih.gov/articles/PMC4555849/ . Covers implementations, normalization and empirical comparisons; no all-fixed-β MRP threshold theorem located.
- *Convergence of maximum likelihood supertree reconstruction* (2021): https://aimspress.com/article/doi/10.3934/math.2021513 . Addresses ML consistency/rates, not the MRP uniform-threshold question.
- Searches combined “MRP”, “exponential”, “Robinson-Foulds”, “consistency”, “caterpillar”, “threshold”, and the original title/authors. No prior arbitrary-n, every-fixed-β MRP counterexample was found.

## Boundaries

The standard tree-counting/refinement bijections and the iid law of large numbers are used mathematically, cited as interpretation facts, and are outside the Lean development. The Lean source proves the actual family-specific Fitch polynomial identities, moment arithmetic and inequalities, and a finite transfer theorem whose two exact counting identities are explicit. All source is an uncompiled draft; there is no kernel-validation claim.
