# Prior work, source interpretation and remaining questions

Audit completed 2026-11-29. Result status: **Partial**. Proposed new result: **Claimed** τ-space limit theorem, with an explicit finite-size bound.

## Repository audit

The initial metric-geometry audit inspected `questions.tsv`, existing question directories, searchable history/branches, and open and closed PR metadata. The exact identifiers `gavryushkin2016.1` through `.8` had no matching prior question package. In particular `gavryushkin2016.6` had no matching prior PR. A fresh all-state search for `"gavryushkin2016.6"` again returned no results. An all-state `"cone" "probability"` PR search returned [#166](https://github.com/vltanh/phylogenetics-open-questions/pull/166) and [#61](https://github.com/vltanh/phylogenetics-open-questions/pull/61), whose subjects are quintet-rooting inconsistency and agglomeration counts; neither approaches the τ cone probability problem.

The broader selection audit excluded already approached questions, including [#33](https://github.com/vltanh/phylogenetics-open-questions/pull/33) (Amenta), [#44](https://github.com/vltanh/phylogenetics-open-questions/pull/44) (geodesic regions and Lin questions), [#180](https://github.com/vltanh/phylogenetics-open-questions/pull/180) (tropical convexity), and [#200](https://github.com/vltanh/phylogenetics-open-questions/pull/200) (Kupczok median). Related discrete-time and t-space work, including [#208](https://github.com/vltanh/phylogenetics-open-questions/pull/208) and [#244](https://github.com/vltanh/phylogenetics-open-questions/pull/244), does not establish this cone-probability asymptotic. Separate current work on the other Gavryushkin questions is coordinated outside this directory.

Repository search can miss unindexed text or unpublished work. This audit is a documented overlap check, not a proof of absolute novelty.

## Primary literature

1. **Gavryushkin and Drummond (2016), The space of ultrametric phylogenetic trees.** [DOI](https://doi.org/10.1016/j.jtbi.2016.05.001), [audited arXiv v5](https://arxiv.org/abs/1410.3544v5). Section 4 defines τ coordinates and explicitly bounds each by a common constant. Problem 17 and footnote 18 ask about equal normalized cube/simplex volume. The paper establishes CAT(0), efficient τ geodesics and positive cone volume. It does not give the large-n τ probability limit. The submitted result uses that exact cube-volume convention.
2. **Owen and Provan (2011), A fast algorithm for computing geodesic distances in tree space.** [DOI](https://doi.org/10.1109/TCBB.2010.3), [preprint](https://arxiv.org/abs/0907.3942). The one-block support-extension test is the published geometric input, recast as a weighted cross-compatible-set inequality. This criterion and its algorithm are not new contributions here.
3. **Kingman (1982), On the genealogy of large populations.** [DOI](https://doi.org/10.2307/3213548). Uniform block-pair mergers give the ranked-history law. The paper in this package supplies the elementary history count, survival telescoping and root interleaving count so the relevant identities can be checked directly. It does not identify uniform lengths with ordinary Kingman exponential waiting times.
4. **Lin, Sturmfels, Tang and Yoshida (2017), Convexity in tree spaces.** [DOI](https://doi.org/10.1137/16M1079841), [preprint](https://arxiv.org/abs/1510.08797). The τ complex is the order complex of the partition lattice. Section 5 reports empirical BHV cone frequencies for another normalized-tree sampler. Those experiments are not a τ asymptotic theorem and do not use the same geometric sampling model.
5. **Grindstaff and Hoekzema (2026), Nested tree space: a geometric framework for co-phylogeny.** [arXiv:2604.05056v2](https://arxiv.org/abs/2604.05056v2). Section 2.2 restates the ranked-history count and explicitly gives the product decomposition into the reduced `(n−2)`-dimensional τ space and the common youngest-time coordinate. Its result concerns nested-tree CAT(0) geometry; no cone-probability or uniform-sampling asymptotic is stated.

Targeted two-engine searches included τ/tau-space cone probabilities, cone-path limits for random ranked trees, the source authors plus cone probability, and the recent nested-tree generalization. The primary sources above were inspected. No published version of the proposed τ limit theorem was located. The search does not justify a claim that every possible literature variant has been excluded.

## Measure and small-case interpretation

The source's common coordinate bound makes equal-cell uniform volume a probability law. The theorem genuinely covers that law; it does not substitute uniform squared lengths or a Dirichlet simplex measure.

The source writes `μ₃=1`. Under independent unconditional equal-cube draws there are three equally likely reduced rays, so the cone probability is `2/3`. Conditional on the topologies differing, it is `1`. For general `n`, conditioning changes the probability to `μ_n/(1−1/h_n)`, where `h_n=n!(n−1)!/2^(n−1)`. Both versions converge to one. The manuscript treats this as a normalization distinction rather than dismissing the source.

## Established and open

Established in this draft: a sharp uniform bound for any fixed partition to refine an independent uniform-history root split; a deterministic four-event/peripheral-mass certificate; an explicit finite-size probability bound; the limit one for the original uniform τ cubes; a balanced-moment extension and a more general vanishing-peripheral-mass criterion.

Open here: BHV and t-space limits under the original volume conventions; exact finite-n τ values beyond the small-case observation; optimal rate and leading constant; a useful description under biologically motivated rank-dependent length laws; full formal construction of the stochastic genealogy and geometric cone correspondence.

We deliberately stopped before a transport-polytope/volume extension, since the τ limit directly answers a named original subquestion and yields a more consequential standalone result. No transport characterization is claimed in the paper or Lean package.

## Follow-up on the original remaining cases

The uniform τ-cube result is strengthened here to `1−μ_n=O(1/n)`, using the original iid cube coordinates and their exact squared-length second moments. The balanced-moment theorem continues to cover more general dependent length laws at its earlier rate. Neither rate is claimed sharp.

For **BHV equal-cube volume**, common positive splits forbid a star-crossing geodesic. Bryant–Steel, *Computing the distribution of a tree metric*, Theorem 4 and its following remark ([primary preprint](https://arxiv.org/abs/0810.0868)), recover the classical Poisson limit with mean `1/8` for shared nontrivial splits of two independent uniform binary topologies. Rooted `n`-taxon topologies correspond to unrooted `(n+1)`-taxon topologies with a distinguished outgroup. Consequently the known results imply `limsup μ_n ≤ exp(−1/8) < 1` for positive edge lengths. This is an elementary corollary of established literature, **not a new theorem of this package**. It rules out transferring our τ limit of one to BHV; it does not identify the BHV limit or prove its existence.

For **t-space equal-simplex volume**, the final Gavryushkin–Drummond paper already gives positive cone volume (Example 12, with cone status equivalent to `y ≥ (x+z)/2`) and positive noncone volume for every topology pair (Theorem 13). Thus a universal zero-cone assertion is false. The ordered-time simplex law is different from iid interval-cube sampling, and the t-space metric permits intermediate partitions absent from both endpoints. Our partition-axis weighted orthant criterion therefore does not directly apply. No t-space asymptotic is established here.

A possible further τ refinement uses bounded-variable concentration in place of Chebyshev. This was not needed for the unrestricted `O(1/n)` theorem and is not included among the current manuscript/Lean claims. Exact constants and matching lower bounds remain open in this package.
