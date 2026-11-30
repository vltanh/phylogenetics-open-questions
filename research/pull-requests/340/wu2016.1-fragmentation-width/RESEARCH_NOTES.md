# Research and novelty audit

Date: November 29, 2026. Question: `wu2016.1`.
Baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository screen

A separate audit screened 286 pull-request titles/bodies, 309 reachable refs,
and 9,879 unique historical text/source blobs. It found no substantive prior
attempt at `wu2016.1` or `wu2016.2`, and no corresponding question directory.
A semantic cross-ID screen also covered `stells2.2`, `rosenberg2002.1`,
`degnan2009-gene.4`, `degnan2009-gene.5`, `disanto2016.1`,
`disanto2019-enumeration.2`, and `adams2020.2`.

Related but distinct existing work includes PR 151 on compact-history extrema
and PR 284 on sequence site-pattern pruning. Neither gives this exact weighted
CAC algorithm. A main-branch full-text search found history-counting and
coalescent interpretations in `himwich2020.1-caterpillar-history-spectrum` and
`degnan2015.1-wicked-forests`; these do not address the present state transform.

This audit is a baseline snapshot. It does not assert that other sessions cannot
publish additional work after the screen.

## Primary literature

| Source | What was checked | Consequence |
|---|---|---|
| [Wu 2016](https://pmc.ncbi.nlm.nih.gov/articles/PMC4908345/), Sections 3–4 and 6, DOI `10.1093/bioinformatics/btw261` | CompactCH aggregates complete histories by population lineage counts; polynomial in genes for fixed population count. | The unrestricted growing-population question remains broader than this known result. |
| [Pei–Wu 2017](https://academic.oup.com/bioinformatics/article/33/12/1789/2982054?searchresult=1), DOI `10.1093/bioinformatics/btx079`, Sections 3.1–3.3 | CAC is exactly the vector of lineage counts for population-maximal gene subtrees. Section 3.3 gives different fine coefficients inside a CAC and uses one fixed within-subtree ordering. | CAC representation is existing. Our exact weights, seed multipliers and join factors are the proposed contribution. |
| [Truszkowski–Scornavacca–Pardi 2021](https://arxiv.org/pdf/2001.06741), DOI `10.1016/j.tpb.2020.12.002` | Exact polynomial algorithm for monophyletically concordant trees. Section 5, PDF pages 19–20, lists nonconcordant probabilities as future work. | The concordant subclass was already answered and is not claimed as new. |
| [Stadler–Degnan 2012](https://pmc.ncbi.nlm.nih.gov/articles/PMC3637458/), DOI `10.1186/1748-7188-7-7` | Polynomial evaluation with a fixed ranking of gene coalescences. | Does not solve unranked gene topology evaluation without summing rankings. |
| [Yu–Nakhleh 2013](https://pmc.ncbi.nlm.nih.gov/articles/PMC3852049/), DOI `10.1186/1471-2105-14-S15-S6` | Weighted ancestral configurations keep the identities of extant lineages, probability weights, and network bookkeeping. | Distinguish that phrase from our residual-completion weighting and identity collapse. |
| [Disanto–Rosenberg, non-equivalent ACs](https://pmc.ncbi.nlm.nih.gov/articles/PMC5851864/), Section 3.1 | Wu's older equivalence groups configurations by residual subtree shape, not just counts. | Our weighted count transform can combine different residual shapes. |
| [Degnan–Salter 2005](https://doi.org/10.1111/j.0014-3820.2005.tb00891.x) | Standard exact finite-history decomposition. | Biological probability interpretation used by both algorithms. |

Searches included exact titles and combinations of: `gene tree probability
polynomial discordance`, `compact ancestral configurations exact weighted`,
`STELLS2 coalescent coefficient maximal`, `coalescent maximal clades algorithm`,
`gene tree probability treewidth parameterized #P`, and 2024–2026 follow-up terms.
Both search engines were used. No searched primary source stated the weighted-CAC
exactness theorem or the active-component-width bound. This is evidence from the
search, not a guarantee that the idea is unpublished.

## Choice and strengthening

The question is a decade old, has a clearly stated computational bottleneck,
and admits an exact improvement in the direction of the original algorithms.
The key step is to store probabilities multiplied by the number of future
compatible completions. This repairs the exactness issue of CAC transfer
without introducing new fine states.

The initial total-fragment-width bound was strengthened to the exact state
volume `V_b = product |C|`, and then to active width: singleton fragments cost
one state. Active width one already permits arbitrarily many independent
discordant triples below a shared backbone. The draft also characterizes the
history weighting as the unique normalized solution of the unit-decrement
recurrence.

## Established and remaining

Established in the mathematical draft: weighted cherry-transfer identity,
exact branch transfer, exact assembly factors, exact whole-program evaluation,
state-volume bound, a growing discordant polynomial class, and uniqueness.
The main numbered program theorem has matching Lean statements and proof
scripts, reviewed as source but uncompiled.

The labelled-tree compiler and Kingman interpretation have complete hand
arguments in the paper. Raw-tree parsing, compiler correctness in Lean,
continuous-time probability formalization, formal source-code complexity,
compiled proof validation, certified floating-point numerics and practical
large-data benchmarking remain unfinished. Arbitrary active width may still
be exponential. No hardness result is inferred from an exponential algorithm.

No claim is made about question `wu2016.2` (sequence-likelihood integration).
