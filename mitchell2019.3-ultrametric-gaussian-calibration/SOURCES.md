# Selection and source audit

Audit date: **2026-11-29**. Catalogue snapshot: main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository screen

The catalogue family contains twelve questions, ten marked theoretical. Before choosing this question, the coordinating agent screened all 286 available open/closed PRs, 307 branch names, and the relevant statistics branch trees. Exact-ID searches for `mitchell2019.3` and broader `ultrametric`, `mitchell2019`, `singular`, and `asymptotic` searches were included.

- **Previously approached and excluded:** [`mitchell2019.2`, PR #55](https://github.com/vltanh/phylogenetics-open-questions/pull/55), exact topology-frequency tests with a least-favorable star. Its statistic compares topology models within the trinomial tree family. This package studies Gaussian distance goodness of fit; it does not rework #55.
- **Different questions checked:** ultrametric/tropical geometry PRs #7, #18, #27, #33, #41, #71, #90, #141, #152, #174, #176, #180, #188, #232, #248 and #275. They did not address this Gaussian three-point testing question.
- **Selected:** `mitchell2019.3`, no earlier directory or PR found. `question.json` is the exact catalogue-row snapshot.
- **Parallel work:** a separate agent considered `mitchell2019.5`, planar-fan distribution formulas. This package is standalone and concentrates on the actual covariance-aware distance statistic, uniform calibration, and confidence-envelope implementation.

Repository screening is evidence against duplication, not a proof of exhaustive priority.

## Primary sources read

1. **Mitchell, Allman and Rhodes (2019)**, *Hypothesis testing near singularities and boundaries*, EJS 13, 2150–2193. [DOI](https://doi.org/10.1214/19-EJS1576), [PMC full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7643865/), [arXiv manuscript](https://arxiv.org/pdf/1806.08458).
   - Section 8 proposes distance-based three-point tests and describes the problem with choosing the smallest distance near a star.
   - Theorem 3.1 and the Gaussian distance-to-model viewpoint are prior work, not claimed here.
   - The 2018 arXiv version has different section/page numbering; the published catalogue reference is Section 8, page 2182.

2. **Borell (1975)**, *The Brunn–Minkowski inequality in Gauss space*, Inventiones Mathematicae 30, 207–216. [DOI](https://doi.org/10.1007/BF01425510), [author-paper scan hosted by USC](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/Borell-Subspace-original.pdf).
   - Theorem 3.1, inequality (3.2), gives the Gaussian erosion bound used explicitly in the proof.
   - The present argument applies the bound cell by cell, combines convexity of `Φ(Φ⁻¹(p) − r)` with masses at most 1/2, and specializes the result to the ultrametric complement. No novelty is claimed for Gaussian isoperimetry.

3. **Berger and Boos (1994)**, *P values maximized over a confidence set for the nuisance parameter*, JASA 89, 1012–1016. [Publisher](https://www.tandfonline.com/doi/abs/10.1080/01621459.1994.10476836), [DOI](https://doi.org/10.1080/01621459.1994.10476836).
   - The confidence-set p-value principle is classical. We give the explicit topology/gap confidence set and controlled finite gridding for the present Gaussian experiment.

4. **Gu and Li (1998)**, *Estimation of evolutionary distances under stationary and nonstationary models of nucleotide substitution*, PNAS 95, 5899–5905. [PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC34493/), [DOI](https://doi.org/10.1073/pnas.95.11.5899).
   - The molecular-clock section uses distance differences and their covariance for relative-rate tests. This is background, not a claim that the new all-topology calibration was already proved there.

## Literature searches and limits

Queries included combinations of `ultrametric`, `Gaussian`, `hypothesis test`, `covariance`, `star singularity`, `Gu and Li`, `three-point`, `tropical hyperplane`, `convex partition`, and `Gaussian isoperimetric`. Both search engines were used; the stronger search checked primary-source coverage. Searches also checked the authors' software pages and MSCquartets documentation. Those document the original trinomial T1/T3 procedures, not the all-covariance Gaussian-distance result developed here.

No searched source was found to answer the exact Gaussian three-point calibration in the form stated here. This is a cautious literature-screen outcome, not a certified first-publication claim. The general convex-cell theorem is a short consequence of classical Gaussian isoperimetry, and specialist review could identify an existing formulation.
