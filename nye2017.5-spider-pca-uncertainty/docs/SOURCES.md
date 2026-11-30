# Source and novelty audit

Audit date: 29 November 2026. Repository base: `0960bcc` on main. Exact target searches for `nye2017.5`, `nye2011.4`, and `nye2014.3` found no PR; root's audit checked all 308 remote heads and main. The shared selection ledger records the prior PCA work that was excluded. No absence-of-prior-art claim is exhaustive.

## Primary question and exact intent

Nye, Tang, Weyenberg and Yoshida, *Principal component analysis and the locus of the Fréchet mean in the space of phylogenetic trees*, Biometrika 104 (2017), 901–922. Section 6 proposes bootstrap refitting and asks for analytical uncertainty results on vertex configurations.

- https://doi.org/10.1093/biomet/asx047
- https://pmc.ncbi.nlm.nih.gov/articles/PMC5793493/

The supplied `docs/question.json` is the unchanged catalogue row. We treat PC1, which is the two-vertex geodesic-segment specialization; higher-order barycentric loci are outside scope.

## Prior results credited

1. Nye (2014), *An Algorithm for Constructing Principal Geodesics in Phylogenetic Treespace*, equation (1) and Section 2.7, explicitly anchors endpoints to projected observations and explains finite endpoint information. Endpoint anchoring/nonidentifiability is not claimed as a new discovery. https://doi.org/10.1109/TCBB.2014.2309599 and https://arxiv.org/pdf/1409.0761.
2. Bickel–Freedman (1981), *Some Asymptotic Theory for the Bootstrap*, Section 6, treats the sample-extreme bootstrap counterexample. The obstruction mechanism is classical. https://doi.org/10.1214/aos/1176345637.
3. Hotz et al. (2013), *Sticky Central Limit Theorems on Open Books*, concerns Fréchet means; we do not repackage that as a new PCA theorem. https://doi.org/10.1214/12-AAP899.
4. Feragen–Nye (2020), *Statistics on Stratified Spaces*, discusses spiders and PCA/stickiness. Targeted searches did not locate the precise full optimizer/endpoint-band result supplied here; the simple top-two reduction and uniform maximum correction should not be portrayed as independently deep new statistical methods.
5. Woodman–Nye (2025), *Brownian motion, bridges and Bayesian inference in phylogenetic tree space*, provides substantial later progress on alternative `nye2014.3`. That probabilistic-model direction was not repackaged here. https://arxiv.org/abs/2506.22135.

## Searches

Primary-source searches included `"tree space" "principal components" bootstrap asymptotic uncertainty`, `"principal geodesic" "bootstrap" "treespace"`, `"principal" "geodesic" "spider" statistics`, `"PCA" "metric star"`, and `"principal component" "tree space" "second moments"`, plus citing references around the source paper. Repository keyword screens included PCA, principal, bootstrap, uncertainty and exact catalogue IDs. The branch `geometry/nye2017-projection-counterexample` is earlier work on a different row, `nye2017.7`, and was excluded.

## Claimed contribution and limits

This is a partial research draft: all finite spider PC1 minimizers are characterized, a sharp moment-box robustness criterion is proved, and exact zero coverage is transferred to canonical fitted-geodesic endpoints even under a separated branching population. Broader novelty review and specialist human review remain pending. No theorem about unrestricted high-dimensional BHV principal-locus asymptotics, general bootstrap consistency, or fixed-topology-only phylogenetic identifiability is claimed.
