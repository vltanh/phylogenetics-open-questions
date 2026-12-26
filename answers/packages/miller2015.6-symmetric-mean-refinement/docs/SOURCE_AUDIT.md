# Source audit and research checkpoint

Audit date: 2026-11-29. Question: `miller2015.6`.

## Original target

Miller, Owen and Provan, *Polyhedral computational geometry for averaging metric phylogenetic trees*, Advances in Applied Mathematics 68 (2015), 51–91, DOI https://doi.org/10.1016/j.aam.2015.04.002. Public author text https://arxiv.org/pdf/1211.7046, version 2, Example 5.5, printed pp.34–35. The published question location in the catalogue is p.85.

The source asks whether the species topology refines the gene-tree Fréchet-mean topology. Its example concerns observed ML gene trees; it does not supply a precise probability-model formulation. We explicitly select the substantive population MSC interpretation and do not claim that arbitrary finite gene samples satisfy the result.

## Prior work and exclusions

- Billera–Holmes–Vogtmann, https://doi.org/10.1006/aama.2001.0759: BHV orthant geometry, isometries under label permutations and CAT(0) framework are background.
- Sturm, https://doi.org/10.1090/conm/338/06080: existence/uniqueness of finite-second-moment barycenters in CAT(0) spaces is background.
- Anaya et al., https://doi.org/10.1016/j.aam.2020.102072; author text https://arxiv.org/abs/1907.05937: support inequalities for BHV means, credited as related existing results. The audit found no full homogeneous-automorphism fixed-tree classification there.
- Allman, Long and Rhodes, *Phylogenomic Models from Tree Symmetries*, https://arxiv.org/abs/2303.07383 and https://pmc.ncbi.nlm.nih.gov/articles/PMC10055469/, Section 2: metric-gene-tree exchangeability under cherry swaps is explicit. Our application uses the same generator-equivariance principle for matched whole-subtree symmetries. We do not claim exchangeability as new.
- Classical blocks of imprimitivity explain why equal-cardinality compatible orbits are equal or disjoint. The all-height recursive proof is supplied directly, with no claim to invent that permutation-group concept.

Repository-wide branch-directory and PR screening excluded prior work on BHV distance bounds, conic centroid computation, signed star means, open-book hulls, tropical median/PCA questions, and Wald-space geometry. No existing directory or PR for `miller2015.6` was found in the checked snapshot.

Searches included exact source title + refinement, BHV/Frechet mean + coalescent + inconsistency, species tree + mean + conjecture, and BHV/Frechet mean + automorphism/symmetry/wreath. These are bounded novelty checks, not exhaustive certification. Independent human novelty review remains pending.

## Stopped route

A four-taxon rooted-MSC exploration tested 16 caterpillar species parameter pairs, 10,000 simulated gene trees each, with optimization across all 15 binary orthants. It found correct refinements only and gave no counterexample or uniform proof. That numerical route was stopped; none of its output is used as evidence for the submitted theorem. The finite-sample single-discordant-tree objection was also rejected as an inadequate answer to the intended research question.

The replacement route was structural: unique means inherit exact distributional symmetry. Independent subtree permutations yield the all-arity clade classification and equal-level-length result, with a complete formal draft of this argument.

## What is established / what remains

Established: exact all-height orbit-clade classification; invariant hierarchy containment; fixed weighted trees exactly characterized by source support and level lengths; explicit finite and measure-level risk bridges; bound on extraneous coordinates under approximate symmetry; constructive crossing certificates.

Remaining: the population refinement conjecture for arbitrary species topologies or unmatched demographic parameters; numerical degree of stickiness; full end-to-end MSC/BHV formalization; certified efficient evaluation of orbit-averaged risks; general finite-sample statistical guarantees; Lean elaboration/kernel and Comparator/NanoDa verification; independent publication-priority and human review.
