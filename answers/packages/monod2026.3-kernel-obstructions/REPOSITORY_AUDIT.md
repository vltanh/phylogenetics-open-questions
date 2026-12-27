# Tropical geometry selection and repository audit

Audit date: 29 November 2026. Repository: `vltanh/phylogenetics-open-questions`.
Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507` (`origin/main`).

The catalogue has 29 rows in **Tropical geometry and tropical statistics**, of which 21 are theoretical. Selection checked the main tree, all fetched remote branches and their commit histories, GitHub searches by topic and question identifier, and all 286 pull requests available at the initial audit (including closed PRs). Searching only main would miss most of the previous work. No matching prior question directory or PR was found for `bhatt2026.2`, `bhatt2026.4`, or `monod2026.3` in that snapshot. Absence from these searches is not a proof of mathematical novelty.

## Excluded existing work

| Question | Prior work found | Selection consequence |
|---|---|---|
| `lin2018.1` | [PR 6](https://github.com/vltanh/phylogenetics-open-questions/pull/6): nonstar unique tropical medians | Already approached; excluded. |
| `lin2018.2` | [PR 44](https://github.com/vltanh/phylogenetics-open-questions/pull/44): ordinary-vertex classification and exponential output | Already approached; excluded. |
| `lin2018.3` | Catalogue already marks it solved by the tropical Fermat-Weber polytrope literature | Published answer; excluded. |
| `yoshida2019.1` | [PR 33](https://github.com/vltanh/phylogenetics-open-questions/pull/33): ultrametric Stiefel containment | Already approached; excluded. |
| `yoshida2019.2` | [PR 90](https://github.com/vltanh/phylogenetics-open-questions/pull/90) also addresses failure of nesting for tropical principal polytopes | Overlapping existing work; excluded despite the remaining Stiefel variant. |
| `yoshida2019.3` | [PR 230](https://github.com/vltanh/phylogenetics-open-questions/pull/230): observed-row sampling and exact restricted optimization | Already approached; excluded. |
| `yoshida2019.4` | [PR 188](https://github.com/vltanh/phylogenetics-open-questions/pull/188): exact global Stiefel regression | Already approached; excluded. |
| `yoshida2019.5` | [PR 44](https://github.com/vltanh/phylogenetics-open-questions/pull/44) records Corel's published projection algorithm | Published answer already recorded; excluded. |
| `page2020.1` | [PR 90](https://github.com/vltanh/phylogenetics-open-questions/pull/90): median-containment obstruction | Already approached; excluded. |
| `page2020.5` | [PR 192](https://github.com/vltanh/phylogenetics-open-questions/pull/192): clade/topology feasibility | Already approached; excluded. |
| `comaneci2024.1` | [PR 18](https://github.com/vltanh/phylogenetics-open-questions/pull/18): regular symmetric tropical consensus | Already approached; excluded. |
| `bhatt2026.5` | [PR 233](https://github.com/vltanh/phylogenetics-open-questions/pull/233): evolutionary calibration | Already approached; excluded. |
| `monod2026.1`, `monod2026.4` | [PR 275](https://github.com/vltanh/phylogenetics-open-questions/pull/275): radial laws, exact sampling, center-dependent normalization | Substantially overlapping content; both excluded. |
| `monod2026.5` | [PR 232](https://github.com/vltanh/phylogenetics-open-questions/pull/232): sticky star means | Already approached; excluded. |

## Priorities after exclusion

1. **`monod2026.3`: statistical methods.** The source appeared as [arXiv:1805.12400](https://arxiv.org/abs/1805.12400) in 2018 before its 2026 journal publication. A precise kernel/energy validity characterization is a longstanding, concrete part of this programme.
2. **`bhatt2026.4`: inference optimization.** Prioritize a certified exact improvement to the specific scaled least-squares segment search in the source, with global tree optimization left distinct.
3. **`bhatt2026.2`: biological sampling.** First credit the existing 2-adic beta-splitting construction, then analyze the exact cost of correcting a specified Haar topology proposal to the Yule law. The proposal law must be stated; a result for it does not automatically apply to the source's general random-matrix sampler.

## Deferred questions and recent literature

`speyer2004.1` is the oldest unworked row, but its requested general tropical-Grassmannian description is too broad for a credible short research sprint. Relevant progress includes [Bendle et al.](https://doi.org/10.1016/j.jsc.2023.102224) on the computed Grassmannian, [Speyer-Williams](https://doi.org/10.1090/btran/67) on the positive Dressian, and the 2026 [Early-Lam scaffold preprint](https://arxiv.org/abs/2604.25211). These are prior contributions, not new results of this batch. No resolution of the general fan-classification problem is claimed.

`monod2026.2` already has a concrete published Wasserstein development: [Talbut et al., Probability metrics for tropical spaces of different dimensions](https://doi.org/10.3934/fods.2026001), online December 2025 and in the 2026 volume. The broad programme remains larger than that paper. It was deferred to avoid a vague repackaging of existing statistical techniques.

`bhatt2026.3` is a broad stochastic-evolution programme. It was not opened as a separate package that would duplicate the sampling work or the existing evolutionary-calibration PR.

Each selected question has its own primary-literature discussion, exact claim boundary, theorem correspondence and validation record. The batch uses **Partial** for progress on these broad catalogue questions even when an individual theorem is stated for unrestricted taxon counts.

## Final follow-up

The final review refreshed the PR screen through PR 392 and found no competing `monod2026.3` approach. This follow-up does not change the documented initial 286-PR/308-ref snapshot or the limits of a negative novelty search.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
