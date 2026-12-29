# Selection and literature audit

Audit date: 29 November 2026 (America/Chicago). Repository baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection

Selected `robinson1971.1`, a 1971 theoretical question in “Discrete tree-space metrics and network geometry.” It explicitly proposes extending chance calculations from radius at most three to radius four. Exact radii four/five and unconditional random-pair probabilities have a concrete practical use and a finite local proof route.

Initial audit searched the main tree, repository paths/history, 286 open/closed PR titles and bodies, and unpublished worktree paths. No prior directory or PR matching `robinson1971.1`, its radius-four/five neighborhood objective, or the proposed counting construction was found. A final exact-ID PR search was repeated before publication. These searches are recorded as evidence of a scoped audit, not as an exhaustive novelty certificate.

Excluded prior work included `asano2012.2` (PR 10), `asano2012.3` (PR 210), recent network-isomorphism/RF-moment work, and unpublished `robinson1981.1-general-rf-distribution` work. The latter would overlap the separate general-RF distribution question and was not edited.

Other old rows examined include MAF approximation improvements and arbitrary-degree quartet-distance algorithms. Existing literature substantially advances those original questions: the 2023 duality-based rooted-MAF 2-approximation, the 2025 multiple-unrooted-tree 4-approximation, and the 2013 O(d n log n) arbitrary-degree quartet-distance algorithm. They were not selected as new discoveries.

## Primary sources and exact relation

1. D. F. Robinson, *Comparison of labeled trees with valency three* (1971), [DOI](https://doi.org/10.1016/0095-8956(71)90020-7). Original crossover/chance-probability question. The catalogue locates the closing discussion on p.118; the publisher abstract confirms the labelled cubic-tree and chance-probability setting.
2. J. V. de Jong, J. C. McLeod, M. Steel, *Neighborhoods of Phylogenetic Trees: Exact and Asymptotic Counts* (2016), [DOI](https://doi.org/10.1137/15M1035070), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/arxiv_de_jong.pdf). Full text inspected. It credits known exact NNI radii 1,2,3 and gives asymptotic fixed-radius estimates. Those facts are not claimed as new.
3. C. Semple, M. Steel, *Phylogenetics* (2003), Chapters 2–3. Classical split-equivalence and tree-enumeration background; new whole-tree counting conclusions are not imported from this text.
4. M. Li, J. Tromp, L. Zhang, *On the nearest neighbour interchange distance between evolutionary trees* (1996), [DOI](https://doi.org/10.1006/jtbi.1996.0188). General common-split geodesic preservation is false; this draft makes only a bounded-radius existence assertion. Publisher full text was not retrieved in this session, so the article is credited as known background, not used for a new detailed claim.
5. L. Collienne, F. A. Matsen IV, *Tree Rearrangement Graphs Admit Paths of Decreasing Robinson-Foulds Distance* (2026), [DOI](https://doi.org/10.1007/s11538-026-01748-7). Full text inspected. Its NNI path-existence theorem concerns monotonic RF distance, without shortestness; it does not supply the radius-five geodesic or counts here.

Searches included exact-title/DOI lookups, radius-four/fifth NNI neighborhoods, common-split shortest paths, and general metric-neighborhood counting. No earlier exact fourth/fifth formula was located. Independent specialist review could still identify omitted prior work.

## Strengthening and stopping point

The first route was radius four. The same excursion identity plus the complete six-port diameter bound extends it to radius five. Summing only source counts would not answer the unconditional two-random-tree question, so a separate degree-profile/Prüfer formula was derived. Nineteen profiles suffice for every n.

The draft stops at radius five. Larger radii require additional common-scaffold transport arguments or a controlled account of shortcuts; extrapolating the proof without those arguments would be unjustified. Formal graph/scaffold and Prüfer integration is also explicitly unfinished. These are the next gates, not claims in the current package.
