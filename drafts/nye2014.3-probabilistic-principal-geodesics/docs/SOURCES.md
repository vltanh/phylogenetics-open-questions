# Source and novelty audit — `nye2014.3`

Audit date: 2026-11-30. Status: **Partial**; bounded literature review, not certification of priority.

## The exact question

From Nye (2014), *An algorithm for constructing principal geodesics in phylogenetic treespace*, Section 4.2, p. 314: "Develop a probabilistic model and a fuller theory of distributions on treespace to replace the least squares formulation of principal geodesic analysis." Source DOI: https://doi.org/10.1109/TCBB.2014.2309599; preprint https://arxiv.org/abs/1409.0761.

A full answer would involve general phylogenetic BHV space, possibly unknown noise rates, phylogeny estimation error, and topology-changing, interacting splits. Our exact model solves the finite-spider and product-spider cases, not the full problem.

## Repository audit

- `questions.tsv` contains `nye2014.3`, kind `theoretical`, status `open` in main at `0960bcc7`.
- All-state GitHub PR searches of `vltanh/phylogenetics-open-questions` for exact ID `nye2014.3`, `principal geodesic generative`, and `Gaussian principal geodesic`: **no earlier attempt found**.
- Earlier research has already treated nearby but distinct questions: PR #371 exact global polynomial-language PCA/LDA, #372 two-dimensional orthant convexity, #373 spider PC1 and uncertainty, #467 MSC sampling theory, and #469 higher-order Fréchet-centered coordinate flats. We do not claim any of these as new here. The present package is the first in this repository to derive the anisotropic principal-geodesic **normalizing constant, proper likelihood, information, and fitted-line sampling law** for this model.
- The earlier audit screened 308 remote refs; this follow-up checked the named PRs and exact-ID all-state search. Branches added after that audit may be absent from the old scan. We do not claim that the repository audit proves global novelty.

## Primary publications and exact roles

1. **Nye (2011)**: *Principal components analysis in the space of phylogenetic trees*. Ann. Statist. 39 (2011), 2716–2739. https://doi.org/10.1214/11-AOS915. Defines principal lines, their projections and empirical loss; not a generative statistical model. The fixed-origin two-largest-moment optimizer is credited.
2. **Nye (2014)**: *An algorithm for constructing principal geodesics in phylogenetic treespace*. IEEE/ACM TCBB 11 (2014), 304–315. https://doi.org/10.1109/TCBB.2014.2309599. States the question and a stochastic optimization algorithm which may settle at local optima.
3. **Nye, Tang, Weyenberg, Yoshida (2017)**: *Principal component analysis and the locus of the Fréchet mean in the space of phylogenetic trees*. Biometrika 104 (2017), 901–922. https://doi.org/10.1093/biomet/asx047. Existing principal surfaces using weighted Fréchet mean loci; distinct from our anisotropic density.
4. **Takazawa and Sei (2024)**: *Maximum likelihood estimation of log-concave densities on tree space*. Statistics and Computing 34, 84. https://doi.org/10.1007/s11222-024-10400-0. Establishes nonparametric log-concave density estimation and analyses spider/open-book geometry; **density estimation is not new in tree space**. We do not claim our density is universally log-concave.
5. **Woodman and Nye (2025)**: *Brownian motion, bridges and Bayesian inference in phylogenetic tree space*. https://arxiv.org/abs/2506.22135, Section 3. Discusses Gaussian kernel distributions on full BHV space and parameter-dependent normalizing constants; develops Brownian transition and Bayesian alternatives. **Gaussian-type distributions are already known**. The present result is the explicit normalizer for the anisotropic line-projection model, global finite-pair MLE, information and nested product likelihood.
6. **Tropical Geometry of Phylogenetic Tree Space: A Statistical Perspective (2026)**: https://doi.org/10.1007/s10013-026-00795-w. Describes both tropical and BHV PCA and existing limitations of higher-order BHV geometry. We do not claim our finite-product nestedness addresses general BHV higher-order geometry.

The mathematical ingredients—Gaussian integrals, normal exponential families, strict convexity of log partitions, KL identifiability arguments, M-estimator consistency, scalar CLT, and sorting—is classical. The proposed contribution is their **specific exact combination for a properly normalized geodesic likelihood on metric spiders**, including the free-location-versus-fixed-origin distinction, all-pair global fit, location Fisher information, and product rank selection. External originality/novelty remains to be checked by a domain expert.
