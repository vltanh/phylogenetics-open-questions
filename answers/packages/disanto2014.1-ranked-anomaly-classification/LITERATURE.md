# Targeted novelty and source review

Review date: 29 November 2026. This is a targeted primary-source check, not a certification of publication priority.

## Closest results

| Source | Established scope | Relationship to this draft |
|---|---|---|
| [Degnan, Rosenberg and Stadler (2012), TCBB](https://rosenberglab.stanford.edu/papers/DegnanRosenbergStadler2012-TCBB.pdf), DOI 10.1109/TCBB.2012.110 | Unranked species shapes admitting an anomalous ranking; Proposition 6 describes greedy optimal interleavings for two populations. | The two-population greedy observation is prior work. The new proposal tests every ancestral cut and proves the converse using all feasible prefixes. |
| [Disanto and Rosenberg (2014)](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2014-TCBB.pdf), DOI 10.1109/TCBB.2014.2343977 | Counts ranked trees certified by NMP subtrees and states the incomplete ranked classification. | The six-taxon example has no NMP subtree but fails an ancestral cut. Thus the proposed criterion goes beyond the class counted there. |
| [Disanto, Miglionico and Narduzzi (2019)](https://arpi.unipi.it/retrieve/e0d6c930-b299-fcf8-e053-d805fe0aa794/Resub.pdf), DOI 10.1007/s00285-019-01392-x | Theorem 1: some globally maximizing ranked gene tree shares the species tree's unranked topology. Lemmas 2–3 construct a nondecreasing-probability transformation toward that unranked topology. Discussion leaves the maximizing rankings variable. | The same-unranked-mode theorem is already known. It does not identify which species rankings admit an anomaly for some lengths. The full text, including Theorem 1 and the discussion, was checked. |
| [Kim, Rosenberg and Degnan (2020)](https://academic.oup.com/mbe/article/37/5/1480/5682417), DOI 10.1093/molbev/msz305 | Ranked/unranked anomaly-zone simulations under birth–death models, small-tree zones and PRANC probability calculations. | Relevant later analysis; no uniform cut criterion or ranked-topology characterization was located. |
| [Kim and Degnan (2020), PRANC](https://academic.oup.com/bioinformatics/article/36/18/4819/5865852), DOI 10.1093/bioinformatics/btaa605 | Likelihood computation and species-tree estimation from ranked gene trees. Greedy consensus appears as an initial species tree in the search. | Practical prior software; its greedy initialization is distinct from the ancestral-cut decision criterion. |
| [Dickey and Rosenberg (2026 preprint)](https://arxiv.org/abs/2602.07426) | Huffman-tree characterization maximizing the count of labeled histories for multifurcating unranked shapes. | A recent superficially similar “maximally probable”/greedy result, concerning history counts rather than conditional MSC ranked anomalies. |

## Search coverage and limitations

Two search indexes were queried for combinations of “anomalous ranked gene trees,” “ranked species trees,” “characterization,” “classification,” “cut,” “hazard,” “greedy,” and “non-maximally probable,” with post-2019 and post-2021 date restrictions. Searches also targeted Disanto/Narduzzi follow-up work and arXiv. The Rosenberg laboratory's [current publications](https://rosenberglab.stanford.edu/publications.html) and [theory research page](https://rosenberglab.stanford.edu/theory.html), updated in 2026, were checked for newer directly relevant papers.

No post-2019 ancestral-cut/hazard classification matching this proposal was located. Date filters sometimes returned old papers with recent crawl dates, so publication dates and actual paper scope were checked rather than treating the search date as evidence of novelty. The retrieved 2020 papers provide the nearest later primary-source context. Specialist review and citation-forward database searches may still reveal overlap not found here.

## Formal source review

The independent mathematical review checked the all-n density argument, support inclusion, root tail, strict exclusive-region margin, adjacent exchange, positive-parameter coupling, and quadratic pointer algorithm. The explicit small-n guard proves a failed cut requires at least five taxa.

The Lean source review checked all 16 targets and the relevant APIs in the pinned Mathlib source, including finite Boolean sums, finite-prefix cardinality, lower-integral monotonicity/additivity, logarithmic inequalities and positive-denominator comparisons. Challenge statements and definitions are generated from the implementation and checked exactly. This review does not establish Lean elaboration, kernel acceptance or executable proof resource bounds. No Lean compilation was performed.
