# Source and prior-work audit

Audit conducted 29–30 November 2026. The scope is question `takazawa2022.5` in the Statistical inference and optimization in tree spaces family. This is a bounded search, not proof of absence of prior work.

## Repository

The root research audit inspected 286 pull-request title/body records, 307 remote branch heads, and the research-directory trees of all 307 heads. Query terms included `takazawa`, the article title, `log-concave`, `log concave`, `bending`, `convex hull`, and the question IDs. No existing Takazawa question directory or matching attempt was found. The selected question's catalogue fields for known results, drafts, and works were empty. Its exact row is preserved in `research/source-question.json`.

Excluded prior work:

- [PR 44](https://github.com/vltanh/phylogenetics-open-questions/pull/44), branch `research/geometry-more-20261129`, already treats finite convex hulls on open books under `lin2017.1–3`: pairwise spine crossings, polyhedral descriptions, and finite iteration. No open-book hull theorem is presented here as new.
- Other existing family directories concerned `miller2015.1/.6`, `penn2023.5`, and `willis2019.3`; they were not reused as unanswered questions.
- `takazawa2022.4` concerns consistency, addressed by later literature identified in the companion family audit; it was excluded before selecting this problem.

The shared selection record is reproduced in `selection-audit.md`. The top-level research records used by the orchestration were `repository-pr-audit.json`, `repository-branch-audit.json`, and `all-head-directory-audit.json`. Those full cross-question records are not duplicated in this one-question archive.

## Primary source and exact target

Yuki Takazawa and Tomonari Sei, [Maximum likelihood estimation of log-concave densities on tree space](https://doi.org/10.1007/s11222-024-10400-0), *Statistics and Computing* 34, 84 (2024); [arXiv:2211.12037](https://arxiv.org/abs/2211.12037). The journal full text, §3.3 equation (18), Theorem 3, and the appendix existence/uniqueness discussion were inspected.

The selected catalogue question asks for alternative shape constraints, including bending at boundaries beyond the one-dimensional case. The source §3.3 introduces a bent class on the three-ray tree space. The present draft analyzes that exact boundary rule, extends its ray count and bend factor, and records higher-dimensional bending as still open.

With source interpolation parameter `λ = s/(s+t)`, equation (18) has the form

`c ≥ min((κ t u(s) + s v(t))/(κ t+s), (t u(s)+κ s v(t))/(t+κ s))`,

where the source uses `κ=2`. Clearing the positive denominators and dividing by `st` gives the secant disjunction `κa+b ≤ 0` or `a+κb ≤ 0`. This is proved in the canonical Lean draft, not taken as an unverified model substitution.

The source's ordinary uniqueness theorem is qualified by probability one. The symmetric sample here has probability zero under independent absolutely continuous sampling. The new result therefore invalidates unconditional deterministic uniqueness and a direct convex-class proof for the bent class; it does **not** refute the source's ordinary theorem or settle almost-sure uniqueness in the bent class.

## Literature comparisons

Both available search indexes were used, with exact-title and author searches and combinations of:

- `Takazawa Sei log concave tree space uniqueness bending`
- `"log-concave" "tree space" "bending"`
- `"log-concave" "star graph"`
- `"tree space" "maximum likelihood" "nonunique"`
- `"bent" "log-concave"`
- `"2211.12037"`

No later finite-union characterization or complete weighted two-point classification for this bent class was found. This supports pursuing the question but is not a claim of exhaustive novelty certification.

Relevant primary comparisons:

1. [Takazawa–Sei (2024)](https://doi.org/10.1007/s11222-024-10400-0) supplies the model, ordinary fitting methods, and the higher-dimensional question. The bent constraint itself is established prior work.
2. [Nye–White (2014), Diffusion on some simple stratified spaces](https://doi.org/10.1007/s10851-013-0457-0), supplies diffusion motivation; no new diffusion-density result is claimed.
3. [Cule–Samworth–Stewart (2010), Maximum likelihood estimation of a multidimensional log-concave density](https://doi.org/10.1111/j.1467-9868.2010.00753.x), supplies the established convex tent-fitting framework. Our solver's new step is enumerating the proved orientation classes, not inventing tent integration.
4. [Lubiw–Maftuleac–Owen (2020), Shortest paths and convex hulls in 2D complexes with non-positive curvature](https://doi.org/10.1016/j.comgeo.2020.101626), and existing PR 44 prevent treating tractable open-book hulls as a new answer. General orthant convex-hull questions were left for a separate attempt.

## Decision

The finite-star decomposition yields a useful exact optimization reduction and resolves a source-model uniqueness issue with a complete family of examples, while keeping the harder higher-dimensional request visibly open. The question is marked **Partial**. Neither the manuscript nor this audit claims the full catalogue question was solved in the literature or by this package.
