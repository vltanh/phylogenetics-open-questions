# Literature and duplication audit (30 November 2026)

Catalogue row: `nye2011.2`, *Principal Components Analysis in the Space of Phylogenetic Trees* (Nye 2011), §6, p. 2737. Nye asks for higher-dimensional principal components and geodesically convex two-dimensional surfaces.

## Repository history

A previously recorded audit of the PCA family checked 308 remote GitHub refs and the relevant PRs. At this continuation, the current catalogue row was retrieved directly from the `questions.tsv` Git blob and prior PCA packages were checked:

- PR #371, `feragen2013.3`, exact global PCA/LDA via algebraic quantifier elimination: a different general but expensive result.
- PR #372, `nye2017.1`, convex hull formulas and two-dimensional CAT(0) orthant hulls: geometric hull computation, not optimal centered coordinate-flat PCA.
- PR #373, `nye2017.5`, weighted PC1 on a single spider and full BHV confidence sets: its deterministic top-two ray score reduction is explicitly credited, and not newly claimed.
- PR #467, `nye2011.4`, coalescent principal-line sampling: a different biological stochastic model with a consensus-anchor transition.
- PR #246, `feragen2013.2`, first principal geodesic on an open book: an already approached question.

The new result is about *Fréchet-mean-centered coordinate flats of arbitrary rank on a product* and their sharp discontinuity at a partly sticky center. A targeted search found no previous directory for `nye2011.2`, but absence is not guaranteed across unpublished or unindexed work.

## Primary literature and its credit

1. Nye, T. M. W. (2011), *Principal components analysis in the space of phylogenetic trees*, Annals of Statistics 39, 2716-2739, DOI https://doi.org/10.1214/11-AOS915. Source question and definition of geodesic PCA.
2. Nye, Tang, Weyenberg, Yoshida (2017), *Principal component analysis and the locus of the Fréchet mean in the space of phylogenetic trees*, Biometrika 104, 901-922, DOI https://doi.org/10.1093/biomet/asx047. Higher-order weighted-mean loci already exist; they are not necessarily convex.
3. Lin, Sturmfels, Tang, Yoshida (2017), *Convexity in tree spaces*, SIAM Journal on Discrete Mathematics 31, 2015-2038, https://arxiv.org/abs/1510.08797. General BHV hulls of three points can have arbitrarily high dimension. This obstruction is not new.
4. Hotz et al. (2013), *Sticky central limit theorems on open books*, Annals of Applied Probability 23, 2238-2258, DOI https://doi.org/10.1214/12-AAP899. Classic sticky/partly sticky Fréchet means. This package does not claim to discover that general phenomenon.
5. Feragen et al. (2013), *Tree-space statistics and approximations for large-scale analysis of anatomical trees*, DOI https://doi.org/10.1007/978-3-642-38868-2_7. Statistical PCA motivation; not a product-spider optimization theorem.

## Novelty and boundary

The intended new combination is a complete arbitrary-rank optimization and nestedness theorem for a constrained geometric class, with an explicit model-specific concentration theorem and a partly sticky *PCA line-selection* failure. Existing general sticky-mean and tree-space PCA work may imply portions of the derivation; independent expert novelty review remains necessary. The method deliberately does not optimize all geodesic convex sets or all Fréchet-mean loci in full BHV.
