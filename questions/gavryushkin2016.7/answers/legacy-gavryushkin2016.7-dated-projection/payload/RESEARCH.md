# Prior-work audit and scope

Reviewed November 29, 2026, America/Chicago. **Partial research claim; priority not certified.**

## Original question

`gavryushkin2016.7` asks to extend `t`-space and its results from ultrametric trees to all time-trees and sampled ancestor trees, and settle efficient computation. The source is Gavryushkin–Drummond, *The space of ultrametric phylogenetic trees*, JTB 403 (2016), 197–208, [doi:10.1016/j.jtbi.2016.05.001](https://doi.org/10.1016/j.jtbi.2016.05.001), Sections 1 and 6. The audited final preprint is [arXiv:1410.3544v5](https://arxiv.org/abs/1410.3544v5). Its Theorem 8 and proof explicitly assert CAT(0) for Euclidean `t`-space; footnote 13 allows removing the height cap. The present proof explains the unbounded ray using nonexpansive height truncation and an increasing union of convex height caps.

## Repository exclusion

The initial metric-question tree/branch/history audit found no pre-existing package for this ID. Fresh all-state GitHub searches independently returned zero PRs for:

- `"gavryushkin2016.7"`
- `"sampled ancestor" OR heterochronous OR "sampling dates"`

Both searches were scoped to `vltanh/phylogenetics-open-questions`; no open-only filter was used. Related work is explicitly distinguished: [PR307](https://github.com/vltanh/phylogenetics-open-questions/pull/307) develops the supporting-tree spectral calibration for `gavryushkin2016.4`. This package cites and reproduces the needed background, then applies it to a different, previously untouched extension question. The local tree/projector Python helpers are attributed adaptations of PR307, not an external package dependency.

## Primary literature checked

| Source | What it already establishes or proposes | Why the claimed theorem here differs |
|---|---|---|
| Gavryushkin–Drummond 2016, final v5 | Continuous ultrametric `t`-space; CAT(0); the proposed extension and open geodesic complexity | Source of the question and ambient geometry. It does not give the dated nearest-point formula or variable-date product-convexity proof. |
| Gavryushkina–Welch–Stadler–Drummond 2014, [doi:10.1371/journal.pcbi.1003919](https://doi.org/10.1371/journal.pcbi.1003919) | Sampled-ancestor biological models and Bayesian inference | Establishes the model, not the continuous chamber metric projection. |
| Gavryushkin 2016 GSA abstract, [doi:10.1130/abs/2016AM-278339](https://doi.org/10.1130/abs/2016AM-278339), [abstract](https://gsa.confex.com/gsa/2016AM/webprogram/Paper278339.html) | Announces sampled-ancestor coordinates; indexed presentation summary states introduction of the ranked SANNI graph | This is a **partial literature approach** to the original question and is acknowledged. The abstract and indexed slide summary do not state the continuous projection or product-convexity theorem. The full 15.9 MB handout was not retrievable through the search service; this is an audit limitation. |
| Gavryushkin, [2018 Otago presentation](https://biods.org/talks/2018_Otago_Maths) | Shows sampled-ancestor and discrete time-tree spaces, then develops ranked/discrete rearrangement questions | No continuous nearest-point formula or variable-date CAT(0) product theorem appears in the accessible presentation. |
| Kim–Rosenberg–Palacios 2020, [doi:10.1073/pnas.1922851117](https://doi.org/10.1073/pnas.1922851117), [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC7682335/) | Metrics for ranked, unlabelled isochronous and heterochronous genealogies using lineage-count matrices | A different metric and an unlabelled model; not the intrinsic labelled Euclidean `t`-metric. |
| Collienne et al. 2021, [doi:10.1007/s00285-021-01685-0](https://doi.org/10.1007/s00285-021-01685-0) | Polynomial geodesics in discrete coalescent-tree space | Discrete rearrangement metric, not arbitrary continuous Euclidean geodesics. |
| Collienne, [2021 doctoral thesis](https://ourarchive.otago.ac.nz/esploro/outputs/doctoral/Spaces-of-phylogenetic-time-trees/9926480078901891) | Discrete coalescent and ranked tree spaces; efficient discrete algorithms and related geometry | The accessible thesis record and abstract concern these discrete spaces, not the projection theorem. No claim of line-by-line review of its full text is made. |
| Berling–Collienne–Gavryushkin 2024, [doi:10.1093/bioinformatics/btae514](https://doi.org/10.1093/bioinformatics/btae514) | Ranked-tree mean methods; pendant extension for non-ultrametric data | Prior use of extension is credited. The proposed new statements concern the continuous intrinsic Euclidean metric, joint stability and exact projection. |
| Sturm 2003, [doi:10.1090/conm/338/06080](https://doi.org/10.1090/conm/338/06080), [author PDF](https://www.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Karl-Theodor_Sturm/papers/paper41.pdf) | Standard CAT(0) product, convex-subset, projection and barycenter results | Used as standard background, not claimed new. The explicit leaf ray is what identifies the dated feasible set as convex. |

Searches used both available search engines and exact/synonym combinations of `time tree`, `t-space`, `sampled ancestor`, `heterochronous`, `sampling dates`, `projection`, `nonexpansive`, `Lipschitz`, `convex` and `CAT(0)`. The generic fact that a maximum of ultrametric-type constraints preserves the triangle inequality is elementary background; the novel claim is its identification as this metric's exact nearest point and the further geometric consequences.

## Claimed advance and limits

The full dated **geometric extension is claimed for the stated metric**: arbitrary nonnegative fixed or variable dates; weak trees with multifurcations, zero edges and coincident marks; exact product distance; unique geodesics; CAT(0); and means inherited from the ambient product. Fixed-date correction has a complete rational O(n²) implementation and unique-nearest-point certificate. The proof allows topology changes.

The original question remains **Partial**, because the efficient general Euclidean `t`-geodesic problem is still open. Our reduction shows that allowing variable sampling dates creates no further general geodesic complexity for this metric, and preserves the original difficulty. We do not claim equivalence with alternate metrics that count a moving ancestral physical node only once. We do not solve projection onto the entire variable-date space, where dates may change, or replace the fixed external time origin by the nonconvex normalization `min(date)=0`.

The coordinating agent and a separate geodesic agent independently reviewed the geometric argument, including the joint event selection, spectral remainder and leaf-ray concavity. Independent human specialist and priority review remain pending. The package records exactly which parts of the Lean draft are conditional on geometric foundations.
