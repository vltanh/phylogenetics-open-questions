# Research audit and decision

Date: 29 November 2026 (America/Chicago). Repository baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Original question and chosen scope

`evans2012.3`, **Phylogenetic metagenomics**, Evans and Matsen (2012): partition the tree in a principal-components fashion using the sign of the product of the first covariance eigenfunctions. Source: Section 6, p. 590; covariance construction in Section 3 and eigenfunction formula (8).

Primary source: [JRSS B paper](https://doi.org/10.1111/j.1467-9868.2011.01018.x), [author-hosted PDF](https://matsen.fredhutch.org/papers/evans2012phylogenetic.pdf), [Berkeley report record](https://statistics.berkeley.edu/tech-reports/789).

The source allows spread placement probability measures. Our example uses four such measures supported on the tips of a unit four-arm tree, with `m=n=2`. On each open arm, the descendant mass is the corresponding tip probability. Thus the finite covariance is literally the source formula. The source's large-sample Gaussian approximation is not needed to establish these deterministic spectral facts.

## Repository exclusion search

The initial audit used all 309 fetched remote refs and all 286 open/closed PR records then returned by the GitHub API, including titles and bodies. Exact-ID searches were supplemented by semantic terms and branch inspection. Searches for `evans2012.3`, sign-product eigenfunction partitions, and related phrases produced no prior result package. This is an observed audit of the stated snapshot, not a guarantee concerning later work or unindexed material.

The first proposed target, `matsen2013-edge-pca.2`, was **rejected** after inspecting the body and `PLACEMENT.md` of [PR #7](https://github.com/vltanh/phylogenetics-open-questions/pull/7), branch `placement-theory-integrals-rarefaction-pca`. The PR already audits length PCA as implemented in the authors' software. That fact is easy to miss because the current main catalogue still labels the row open. We do not duplicate that question's work.

Other prior packages excluded from this session's selection include `evans2012.1` ([#70](https://github.com/vltanh/phylogenetics-open-questions/pull/70)), `mccoy2013.1` ([#7](https://github.com/vltanh/phylogenetics-open-questions/pull/7), [#62](https://github.com/vltanh/phylogenetics-open-questions/pull/62), [#67](https://github.com/vltanh/phylogenetics-open-questions/pull/67)), nonlinear Hill rarefaction `nipperess2013.1` ([#138](https://github.com/vltanh/phylogenetics-open-questions/pull/138), [#161](https://github.com/vltanh/phylogenetics-open-questions/pull/161)), and simultaneous phylofactorization `washburne2017.5` ([#149](https://github.com/vltanh/phylogenetics-open-questions/pull/149)).

## Literature search and exclusions

Searches used both search engines, primary-paper retrieval, and the authors' software documentation. Queries included:

- `"length PCA" phylogenetic`, `"DPCoA" "edge" "equivalent"`, and `"Matsen" "length" "PCA" implemented`.
- `"phylogenetic" "eigenfunctions" "partition" covariance`, `"sign" "product" "eigenfunctions" "Matsen"`, and `"guppy" "lpca" eigenfunction`.
- `PTP species delimitation oversampling multiple rates mPTP AIC 2017`.
- `Ulrike von Luxburg 2007 tutorial spectral clustering eigenvectors rotations eigenspace orthogonal`.

| Work | What is already known | Consequence here |
|---|---|---|
| [Evans–Matsen 2012](https://doi.org/10.1111/j.1467-9868.2011.01018.x), Section 3 and Conclusion | Covariance kernel, finite Gram representation, and the sign-product proposal. | These constructions are credited and adopted literally. |
| [Matsen–Evans 2013](https://doi.org/10.1371/journal.pone.0056859) | Edge PCA and the planned length-PCA extension. | Not a new algorithm claim. |
| [Official `guppy lpca` documentation](https://matsen.github.io/pplacer/generated_rst/guppy_lpca.html) | Length PCA, edge-subdivision invariance, and optional support-overlap rotations already exist; feature remains described as experimental. | Exclude `matsen2013-edge-pca.2`, already audited in PR #7. |
| [von Luxburg 2007](https://doi.org/10.1007/s11222-007-9033-z), Section 8.2; [author/institute record](https://is.mpg.de/publications/4488) | Repeated eigenspaces have nonunique bases; eigensolvers choose an arbitrary orthonormal basis. Invariant spectral embeddings are standard. | Do not claim a new general degeneracy warning, projector kernel, or spectral-clustering paradigm. |
| [Kapli et al. 2017, mPTP](https://doi.org/10.1093/bioinformatics/btx025) | Separate within-species rates address uneven sampling and divergent diversity; AICc penalizes and selects among rate-rich delimitations. | The extra-rate-criterion direction of candidate `zhang2013.3` is already substantially answered. Exclude it; no new PR for that target. |

No located primary source gave the exact collinear-or-orthogonal generic-frame criterion or the explicit positive placement-data families in this package. Absence of a search hit is not a proof of novelty. The manuscript therefore distinguishes these **scoped claimed results** from classical tools and labels the original problem **Partial**.

## What is established

1. Exact rank-two pairwise coassignment classification, constructive nodal-free witnesses, and a linear-time two-line test for arbitrary finite row collections.
2. An exact four-arm realization with two distinct nodal-free partitions of the same full positive eigenspace.
3. Positive, normalized read-data perturbations with simple spectra, exact eigenvalues, and arbitrarily small data separation while retaining the two partitions.
4. Basis-invariant kernel classes and their exact information characterization; a strict-margin threshold decision bound.

## What remains open

- A comparable complete characterization for higher-rank sign-product partitions.
- A biologically justified choice of retained spectrum, coarse grouping, or threshold.
- Population guarantees, tree/alignment uncertainty, and empirical performance.
- Scalable certified eigensolvers with irrational eigenvalues/functions.
- Formal metric-tree measure theory and source-to-Gaussian-limit theory.
- Lean elaboration, compilation, kernel and comparator verification of this draft.

The rank-two theorem concerns every pair's generic frames; no claim is made that a zero product has an intrinsic positive/negative assignment. The tree example's products are all strictly nonzero, so its partition difference survives that qualification.
