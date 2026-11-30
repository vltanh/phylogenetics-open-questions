# PCA question selection and prior-work audit

Audit date: 2026-11-29 (America/Chicago). Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Scope and selection

The exact catalogue family **Principal component analysis and dimensionality reduction** has 19 rows, of which 14 are theoretical. Experimental-only rows were excluded. The three selected questions had no existing question directory or matching PR identified in this audit.

| Priority | Question | Reason to work on it | Scope being pursued |
| --- | --- | --- | --- |
| 1 | `feragen2013.3` | Older problem; an exact optimization method and a sharp structural criterion are attainable. | LDA on arbitrary finite metric trees and exact endpoint optimization along a fixed carrier geodesic. The anatomical tree space in the source is much broader. |
| 2 | `nye2017.1` | A finite hull characterization can settle a whole geometric class and support projection algorithms. | All finite-dimensional open books, with arbitrary numbers of input points and pages; suitable BHV product subspaces. |
| 3 | `nye2017.5` | Uncertainty needs a precise target and a check of the proposed bootstrap. | Principal geodesics on arbitrary metric spiders, canonical endpoints, and exact bootstrap support obstructions. General BHV asymptotic theory remains outside this scope. |

These are **Partial** answers to the catalogue questions. A complete theorem within a restricted class is not a solution of the unrestricted question.

## Repository audit

A fresh clone exposed 308 remote refs and 852 reachable commits. All 308 ref trees were scanned for top-level directories matching `nye2011`, `nye2014`, `nye2017`, `feragen2013`, or `pca`. The selected three question IDs had no matching directory. PR searches included all states and exact paper/question IDs plus PCA, principal, convex hull, bootstrap, and LDA. Relevant prior work was inspected and excluded:

- [PR 246](https://github.com/vltanh/phylogenetics-open-questions/pull/246): `feragen2013.2`, exact free-endpoint PC1 on two-dimensional open books.
- [PR 6](https://github.com/vltanh/phylogenetics-open-questions/pull/6): `nye2017.2`, signed Fréchet means on metric stars.
- [PR 77](https://github.com/vltanh/phylogenetics-open-questions/pull/77): `nye2017.7`, an unbounded fitting-error family for the geometric projection algorithm. This already-worked question was dropped during triage.
- [PR 90](https://github.com/vltanh/phylogenetics-open-questions/pull/90): `page2020.1`, tropical PCA median containment.
- [PR 230](https://github.com/vltanh/phylogenetics-open-questions/pull/230): `yoshida2019.3`, row-restricted tropical sampling.

The last two belong to related tropical questions, rather than this exact catalogue family; they were screened to avoid substantive overlap. Search results are evidence of a targeted audit, not a guarantee that no unindexed or unpublished prior work exists.

## Literature resolutions and remaining rows

| Question | Audit conclusion |
| --- | --- |
| `nye2011.1` | **Answered in subsequent literature for the stated simple-line restriction.** Nye (2014), §2.7, explicitly removes the restriction to simple geodesics. GeoPhytter remains a stochastic optimization method and does not guarantee a global optimum. |
| `nye2011.2`, `nye2014.1` | Higher-dimensional descriptors were developed by Nye et al. (2017) using weighted Fréchet mean loci. These loci need not be geodesically convex. This is substantial later progress; it does not validate a general two-dimensional convex-hull construction. |
| `nye2011.4` | Population-genetic PCA sampling theory is broader than the tractable results selected here. Deferred without claiming a resolution. |
| `feragen2013.1` | The catalogue already records several published PCA definitions and computational methods. An umbrella question with substantial prior answers; a specific unresolved optimization direction was chosen instead. |
| `feragen2013.2` | Already worked in PR 246; excluded. |
| `feragen2013.3` | Selected, focusing on the LDA objective of the source, with its unnormalized within-class scatter. |
| `feragen2013.5` | Broad anatomical-tree distance/modelling question. Deferred; no claim of a literature resolution. |
| `nye2014.2` | Tropical PCA provides a published alternative descriptor. Universal comparative superiority is not established by those papers; no such claim is made here. |
| `nye2014.3` | Woodman and Nye (2025) construct Brownian transition-kernel models and Bayesian inference on BHV space. This directly addresses the probabilistic-model direction; a complete theory of PCA uncertainty remains a separate question. |
| `nye2017.1` | Selected. Arbitrarily high dimension of three-point BHV hulls is already established by Lin et al. (2017); it is background, not a new claim here. |
| `nye2017.2` | Already worked in PR 6; excluded. |
| `nye2017.5` | Selected. Classical failures of bootstrapping extremes and endpoint nonidentifiability must be credited, rather than presented as newly discovered phenomena. |
| `nye2017.7` | Already worked in PR 77; excluded. |

## Primary sources used in the shared audit

1. Nye (2011), *Principal components analysis in the space of phylogenetic trees*, [DOI](https://doi.org/10.1214/11-AOS915).
2. Feragen et al. (2013), *Tree-space statistics and approximations for large-scale analysis of anatomical trees*, [DOI](https://doi.org/10.1007/978-3-642-38868-2_7), [author-repository record](https://researchprofiles.ku.dk/en/publications/tree-space-statistics-and-approximations-for-large-scale-analysis/). The source uses vector-valued edge shapes in a generalized BHV space; it is not a metric tree.
3. Nye (2014), *An algorithm for constructing principal geodesics in phylogenetic treespace*, [author manuscript](https://arxiv.org/abs/1409.0761), [DOI](https://doi.org/10.1109/TCBB.2014.2309599). Section 2.7 removes simple-line restrictions; equation (1) includes endpoint-anchor penalties.
4. Nye, Tang, Weyenberg and Yoshida (2017), *Principal component analysis and the locus of the Fréchet mean in the space of phylogenetic trees*, [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC5793493/), [DOI](https://doi.org/10.1093/biomet/asx047). Sections 2.3 and 6 state the selected hull and uncertainty directions.
5. Lin, Sturmfels, Tang and Yoshida (2017), *Convexity in tree spaces*, [author manuscript](https://arxiv.org/abs/1510.08797).
6. Yoshida, Zhang and Zhang (2019), *Tropical principal component analysis and its application to phylogenetics*, [DOI](https://doi.org/10.1007/s11538-018-0493-4).
7. Page, Yoshida and Zhang (2020), *Tropical principal component analysis on the space of phylogenetic trees*, [DOI](https://doi.org/10.1093/bioinformatics/btaa564).
8. Woodman and Nye (2025), *Brownian motion, bridges and Bayesian inference in phylogenetic tree space*, [author preprint](https://arxiv.org/abs/2506.22135).

Each question package contains its own more specific source review and proof-scope record. No external submission or source-author endorsement is implied.

