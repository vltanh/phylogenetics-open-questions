# Question selection, literature audit, and outstanding gates

**Date:** 2026-11-30. **Status:** Partial. **Question:** `billera2001.3`.

## Repository duplication screening

Audited the main `questions.tsv` family "Metric geometry and geodesic algorithms" (26 rows), the current repository's open/closed pull requests by exact question ID and topical keywords, and the completed nearby projects. Exact-ID search returned no PR for `billera2001.3`. Existing connected PRs of potential overlap:

- [#472](https://github.com/vltanh/phylogenetics-open-questions/pull/472), `billera2001.2`: exact BHV multipartite mean formula and consensus comparison. **Our mean formula is cited and reused, not claimed new.** The present deliverable is finite-sample confidence and topology certification under distributional assumptions.
- [#225](https://github.com/vltanh/phylogenetics-open-questions/pull/225), `willis2019.3`: pooling tree estimate uncertainty. Its question and technique differ from the present exact finite-sample multipartite split-support test.
- [#373](https://github.com/vltanh/phylogenetics-open-questions/pull/373), `nye2017.5`: confidence inference for full BHV principal loci (PCA), a different statistical target.
- [#44](https://github.com/vltanh/phylogenetics-open-questions/pull/44), `owen2011-fast.1` and `lin2017.1-3`: SOCP centroids and open-book hulls; no finite-sample confidence theorem of the present form.
- [#147](https://github.com/vltanh/phylogenetics-open-questions/pull/147), `miller2015.6`: symmetric ultrametric tree-mean behavior; separate sampling question.

GitHub exact-ID searches returned zero matches also for several other original geometry questions. Topics searched in PR metadata included `"confidence" "tree"`, `"confidence regions"`, `"confidence sets"`, `"BHV" "mean"`, and `"stickiness"`. These searches are evidence of no discovered overlap, **not exhaustive priority certification**.

## Literature already answering important portions

1. **Billera, Holmes, Vogtmann (2001)**, *Geometry of the space of phylogenetic trees*, doi:10.1006/aama.2001.0759. Defines the CAT(0) orthant space and the original probability/isocontour motivation. Its general statistical question is open-ended.
2. **Amy Willis (2019)**, *Confidence Sets for Phylogenetic Trees*, JASA, doi:10.1080/01621459.2017.1395342. Already develops log-map confidence sets for the population tree mean. Its asymptotic/statistical setting is different; **not a new general confidence-set invention here**.
3. **Victor-Emmanuel Brunel and Jordan Serres (2024)**, *Concentration of empirical barycenters in metric spaces*, ALT/PMLR 237, https://proceedings.mlr.press/v237/brunel24a.html. Already proves dimension-free finite-sample CAT(0) barycenter concentration under suitable assumptions. We credit rather than rebrand this general result. The present result uses direct page moments and outputs exact topology tests plus a rational radius on a recognizable class.
4. **Anaya et al. (2020)**, *Properties for the Fréchet mean in Billera--Holmes--Vogtmann treespace*, doi:10.1016/j.aam.2020.102072. Establishes general necessary/sufficient and sufficient edge-weight mean criteria and orthant preprocessing. The split topology inference problem is thus already partially answered. Our class-specific inequalities should be understood as special-purpose, not first-ever conditions for mean splits.
5. **Lammers, Tran Van, Nye, Huckemann (2023)**, *Types of Stickiness in BHV Phylogenetic Tree Spaces and Their Degree*, arXiv:2304.05025. Existing sticky topology/statistical theory; our page-switch stability proof does not assume away the sticky strata.
6. **McDiarmid (1989)** and **Hoeffding (1963)**. The bounded-differences/ bounded-sum concentration inequalities used in the paper are classical, not newly proved.
7. **Repo PR #472 (2026)**. Companion AI-assisted manuscript/Lean draft explicitly derives the exact wedge mean optimization and complete-multipartite recognition. We reuse those formulas in a separate theoretical inference problem, citing the contemporaneous work.

Targeted web searches also included `BHV tree-space finite-sample mean support confidence`, `confidence sticky phylogenetic mean`, `metric-space sample concentration tree`, and `BHV split mean confidence` and inspected primary-source abstracts/theorem descriptions. We did **not** locate an identical finite-sample combination of exact page/split certificates, rational dyadic bounds, and the explicit switched-page stability formula; novelty remains provisional.

## Scope, nonclaims, and open steps

**Claimed for the explicitly restricted model:** exact coverage of mean position, topology-page certification, sticky-origin certification, positive-split certification, and an implementable algebraic/rational decision procedure for all taxon counts. The support universe and population radius caps are externally known, independent of the sample; the data are i.i.d.

**Not claimed:** a confidence ball valid for arbitrary unknown supports or unbounded length laws; an adaptive valid choice of bounds from observed sample maxima; polynomial bit-time for symbolic radical comparison; exact general BHV mean computation; an improved general CAT(0) concentration theorem; fully formalized stochastic/tree metric Lean proof. The negative single-ray contamination theorem prohibits uniform bounded-radius coverage without a scale/tail assumption.

**Useful next work:** robust unbounded-tail alternatives with directly estimable scale and stated moments; data-dependent empirical Bernstein radii; support-universe inference with a valid multiple-testing correction; general tree-space topology confidence beyond multipartite graphs; running Lean and Comparator; independent mathematical and publication-priority review.
