# Source and prior-work audit

Audit date: 2026-11-29. Exact catalogue identifier: `huber2023-computing.3`.

The `questions.tsv` row asks: “Is it possible to improve the run time of Algorithm 1, for instance by computing N(S) in O(n²) time with ideas of Brandes and Cornelsen, or by parallelization?” It is listed under “Reconstruction and reconciliation from multiple input trees”, with status open and source Section 6, p. 560.

## Primary source and dependency map

Katharina T. Huber, Vincent Moulton and Andreas Spillner, *Computing consensus networks for collections of 1-nested phylogenetic networks*, JGAA 27(7), 541–563 (2023), [DOI 10.7155/jgaa.00633](https://doi.org/10.7155/jgaa.00633).

- [Published paper](https://www.jgaa.info/index.php/jgaa/article/download/paper633/2319/2126).
- [Author version](https://ueaeprints.uea.ac.uk/id/eprint/92811/1/encoding_one_nested_networks.pdf), used for local extraction. Its preliminary pagination differs from the published paper.

| Source item | Role in this draft |
|---|---|
| Definitions 8 and 10 | Literal set-pair order and NC1–NC5 axioms, copied mathematically into `Defs.lean` |
| Lemma 9 | Partial-order fact also reproved in `Order.lean` |
| Lemma 17 | Existing side-path interpretation connects the first outside-H ancestor to the source Algorithm 3 loop |
| Theorems 12 and 19 | Existing canonical reconstruction gives network/encoding interpretation of the explicitly matched graph |
| Lemma 20 at `(1/2,2/3)` | Existing compatibility of the consensus system at the original Algorithm 1 thresholds |
| Lemma 21 | Existing sharp bound `M ≤ 3n−2` |
| Algorithms 1 and 3; Theorem 22 | Original reconstruction/completion and `O(tn²+n³)` consensus runtime |

New results: strict-taxon pointer scan; fibre-minimum marking; exact cover characterization; exact first-outside-fibre/strict-head-parent identity; actual adjacency equality; deterministic quadratic reconstruction and the resulting `O(tn²)` end-to-end consensus bound. The paper does not claim a new network-encoding characterization or a new size theorem.

## Duplicate and later-literature checks

Exact GitHub PR searches for `huber2023-computing` and `huber2023-computing.3` found no existing PR for this question. A parent-agent inventory of the contemporary repository PRs also found no conflicting owned identifier. The following targeted searches used two web search systems:

- `"1-nested" consensus greedy loose 2024 2025 2026`
- `"1-nested" "axiomatic" consensus`
- `"set pair" "greedy consensus" network`
- `"1-nested" "quadratic" consensus reconstruction`
- `"set pair systems" "consensus" 2024 2025 2026`
- `"Computing consensus networks" "O(n"`

No later quadratic reconstruction result was located. Related work on the space of equidistant phylogenetic cactuses uses set-pair encodings but did not provide the algorithm above in the material found. These are bounded searches, not an exhaustive priority guarantee.

## Selection and parked alternatives

The `.3` algorithm question was preferred after deriving a complete exact-graph route: its improvement applies to every input allowed by the original reconstruction theorem and removes the entire cubic consensus term. The `.2` greedy/loose, `.4` trinet, and `.5` axiomatic questions were not pursued as separate submissions. No result for them is claimed. The previously attempted `markin2019.1` route was excluded.

Only the original fixed thresholds `(1/2,2/3)` are used. We do not extend the source's general threshold statement to arbitrary `p>q`, where preservation of the head required by NC3 needs separate care.
