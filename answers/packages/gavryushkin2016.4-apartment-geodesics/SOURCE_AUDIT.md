# Prior-work and source audit

Audit date: November 29, 2026. Target: `gavryushkin2016.4` (Problem 16); the related complexity question `gavryushkin2016.3` is advanced but not separately claimed solved.

## Repository exclusions

The coordinating audit searched all-state GitHub PRs by question ID and topic, together with the current catalogue and draft directory inventory. No existing exact-ID PR was found for `gavryushkin2016` at selection time. Relevant existing work was excluded:

- [PR 244](https://github.com/vltanh/phylogenetics-open-questions/pull/244), `collienne2021-discrete.5`: exact `L1` grid limit and quadratic algorithm. It explicitly leaves the original Euclidean metric open.
- [PR 208](https://github.com/vltanh/phylogenetics-open-questions/pull/208), `collienne2021-discrete.2`: compressed discrete-coalescent distance, a different metric.
- [PR 44](https://github.com/vltanh/phylogenetics-open-questions/pull/44): BHV centroids/open-book hulls, not this absolute-node-time metric.
- [PR 200](https://github.com/vltanh/phylogenetics-open-questions/pull/200): BHV medians, excluded as already worked on.

## Primary sources checked

1. Gavryushkin and Drummond, *The space of ultrametric phylogenetic trees*, [published DOI](https://doi.org/10.1016/j.jtbi.2016.05.001), [arXiv v5 PDF](https://arxiv.org/pdf/1410.3544). Sections 5.1–5.2 define the metric, pose Problem 11 and describe brute-force corridor minimization; Section 6 poses Problem 16. The final text leaves complexity open. An older indexed version asserting NP-hardness is not treated as the final published answer.
2. Collienne et al., *Discrete coalescent trees*, [DOI](https://doi.org/10.1007/s00285-021-01685-0), [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC8571255/). Its unit-move metric and caterpillar results are distinct from the Euclidean chamber metric. It reports the lack of a general `t`-space geodesic algorithm at publication.
3. Brady and McCammond, *Braids, posets and orthoschemes*, [publisher PDF](https://msp.org/agt/2010/10-4/agt-v10-n4-p14-p.pdf). Background on partition complexes and orthoscheme geometry.
4. Haettel, Kielak and Schwer, *The 6-strand braid group is CAT(0)*, [DOI](https://doi.org/10.1007/s10711-015-0138-9), [author PDF](https://imag.umontpellier.fr/~haettel/Braid%20Groups%20B6.pdf). Background on subspace-lattice embeddings and apartments. No CAT(0) result from this work is assumed to establish our global shortestness.
5. Heller and Schwer, *Generalized non-crossing partitions and buildings*, [published DOI](https://doi.org/10.37236/7200), [arXiv, including corrected version](https://arxiv.org/abs/1706.00529). Spanning-tree apartment background is classical. The article has a corrigendum; the present elementary spectral and parent proofs do not depend on its supersolvability claims.
6. Klemz, Mchedlidze and Nöllenburg, *Minimum tree supports for hypergraphs and low-concurrency Euler diagrams*, [author PDF](https://i11www.iti.kit.edu/extra/publications/kmn-mtshl-14.pdf). The tree-support recognition problem is known. The maximum-score argument in this package is credited accordingly.

## Searches and resulting scope

Queries included `"t-space" "geodesics" phylogenetic complexity`, `"t-space" "apartment" trees`, `"phylogenetic" "spanning tree" "geodesic" ultrametric`, `"partition lattice" "apartment" "spanning tree"`, `"orthoscheme" "Frobenius"`, and `"phylogenetic" "caterpillar" "t-space" geodesic algorithm`. Stronger-source search was used after routine search, and the original full paper was read around the exact problem statements.

No retrieved source was found stating the complete algorithm assembled here: polynomial common-support recognition, exact Euclidean time-space formula, explicit rational path output, every caterpillar against an arbitrary endpoint, and global means. That search outcome is not a proof of novelty. The graph-support test, general apartment background and elementary Hilbert identities are not claimed as new results. Independent expert and publication-priority review remain pending.

The general metric problem is still open in this package. The explicit balanced-quartet obstruction shows that common-support recognition does not cover every pair.

## Final recent-literature check (November 29, 2026)

- Grindstaff and Hoekzema, *Nested tree space: a geometric framework for co-phylogeny*, [arXiv:2604.05056v2, full text](https://arxiv.org/html/2604.05056v2). The introduction distinguishes absolute-node-time `t` coordinates from inter-event `tau` coordinates. Section 2.2 uses `tau_i = t_i - t_{i-1}`; the new `sigma` space uses inter-event gaps of combined host/parasite events. Section 4.3 maps it to products of `tau` spaces. Its CAT(0), geodesic and mean statements therefore concern that different metric. Inspection found no common-spanning-tree apartment formula or caterpillar-to-arbitrary-endpoint theorem for the original Euclidean `t` metric. This paper does not settle the question addressed here.
- Berling, Collienne and Gavryushkin, *Estimating the mean in the space of ranked phylogenetic trees* (2024), [publisher article](https://academic.oup.com/bioinformatics/article/40/8/btae514/7739701), [DOI](https://doi.org/10.1093/bioinformatics/btae514). Sections 2.1–2.3 define and optimize the discrete RNNI metric. Section 2.5 averages node times by rank as a branch-length annotation heuristic. It does not establish exact Euclidean `t`-space geodesics or the common-support global mean theorem in this package.

The final search repeated `"t-space" "geodesic" "caterpillar"`, `"t-space" "apartment" phylogenetic`, and `"time trees" "Euclidean" "geodesic" "spanning"`, including a recent-results search. These additional sources do not change the scope or novelty assessment above; absence of a retrieved duplicate remains a search finding, not a proof of publication priority.

## Extension beyond common tree support (November 29, 2026)

The extended manuscript gives a canonical spectral lower bound for every pair, and a complete polynomial test for attainment by the associated affine chord. The test uses simultaneous flag bases, exact partition-flat recognition, and an intrinsic downset formula for the threshold subspaces. These ingredients extend the recognized class: crossing balanced quartets with both time vectors `(1,8,9)` have no common spanning tree but the test gives exact distance `sqrt(128)`.

Additional searches included `"orthoscheme" "geodesic" "algorithm" lattice`, `"partition lattice" "geodesic" "algorithm"`, `"ultrametric" "t-space" "building" geodesic`, and `"building" "geodesic" "common apartment" flags algorithm`. The common-basis/apartment facts and the principle of using an ambient geodesic to certify a subcomplex path are classical building geometry; see the previously cited Haettel–Kielak–Schwer paper, especially its subcomplex discussion around Lemma 3.13. Those general principles are not claimed as new. No retrieved primary source stated the particular absolute-node-time rank-table bound, its complete partition-prefix attainment algorithm, or the strict quartet extension supplied here. This remains a bounded novelty search, not a certification of priority.

### Investigated route that failed

A tempting further step was to project the spectral matrix of an arbitrary tree to its diagonal in any simultaneous adapted basis, hoping that the result always remained a valid tree. This is false, so neither the retraction nor the mean theorem for graph apartments is asserted for arbitrary flag certificates.

In coordinates obtained by omitting the fifth coordinate of the zero-sum space, take the basis matrix

```text
 0 -1  0  0
-1  0 -1  0
 0  1 -1 -1
 0  0  1  0
```

It is adapted to the endpoint trees `((1,4)_1,((0,2)_2,3)_3)_4` and `(((2,4)_1,0)_2,(1,3)_3)_4`, whose feature vectors are `(1,2,3,4)` and `(4,2,3,1)`. For the third tree `((((0,3)_0,1)_2,2)_7,4)_8`, the spectral matrix diagonal is `(14/3,13/3,11/3,13/3)`. Its first prefix is the third basis line; this line contains no nonzero taxon-pair difference, giving five equivalence classes instead of the required four. The independent projector calculation and rejection are reproduced in `checks/verify_flags.py`.

Remaining open: a general exact algorithm, a hardness theorem, or a further useful class covering inputs that fail this complete spectral-chord attainment test. The general diagonal-retraction route was stopped after the counterexample.
