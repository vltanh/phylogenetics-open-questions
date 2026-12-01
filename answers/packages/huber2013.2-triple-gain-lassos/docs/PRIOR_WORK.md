# Repository and literature audit

Question: **huber2013.2**. Client date: 29 November 2026.
Full repository snapshot: **375 PRs and 408 branches**, retrieved at
2026-11-30 04:19:05 UTC. Main was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. The refreshed category table and newer
PR summaries are included under `docs/audit/`; the full raw snapshot is recorded
in its manifest. A current exact-ID/semantic refresh of all 456 PRs and 488 branches at
2026-11-30 04:56:40 UTC is recorded in `docs/audit/publication_audit.json`; all
Huber and Dress exact/semantic matches remained empty.

## Selection and duplicate exclusions

The original audit had 285 PRs. The refresh read all current PR titles and bodies,
head names and states, all branch names, and the main tree. It matched the 132
theoretical questions in Tree characterization, compatibility and reconstruction
against IDs and semantic families. Existing approaches, including parked work,
were excluded. Main did not change. No exact `huber2013.2` title/body/branch match
was found; no higher-order lasso/gain-graph semantic match was found.

PR #109 studies `huber2013.1`: the possible root-degree spectrum of unknown rooted
trees compatible with pairwise lasso graphs, via clique minors and child-edge
graphs. It is distinct from the incomplete triple-weight matrix studied here.
Earlier triplet-cover work (including PR #320) selects **pairs** of taxa using
triples as combinatorial certificates; it does not observe the total length of
three-taxon subtrees. Our earlier Pachter PR #325 concerns optimal graph
realization, not sparse equidistant tree lassos. Completed PRs #320, #325, #333,
#349 and all prior category exclusions were not reused as research targets.

Some unpublished generic branch contents could not be exhaustively interpreted
from names alone. Prior inventories, main content, all PR bodies and relevant
semantic searches mitigate but do not remove that residual audit limitation.
The snapshot is a search record, not a claim that no unindexed work exists.

## Primary literature and exact boundaries

| Source | Established result or scope | Relation to this draft |
| --- | --- | --- |
| [Huber–Popescu 2013](https://doi.org/10.1007/s11538-013-9815-8), [preprint](https://arxiv.org/abs/1208.5594), Sections 2, 5–7, 9 | Proper equidistant rooted-tree lassos from pairs; four notions; binary coincidence; higher-order question in conclusion. | Original definitions retained, with subtree-weight observations. The general higher-order question remains Partial. |
| [Pachter–Speyer 2004](https://doi.org/10.1016/S0893-9659(04)90095-X), [primary repository](https://authors.library.caltech.edu/records/2v174-rtt49) | A positive weighted tree is determined by the full k-subtree table when n ≥ 2k−1. | Explicit old calibration theorem in the all-k construction. No new full-data reconstruction claim. |
| [Herrmann–Huber–Moulton–Spillner 2012](https://doi.org/10.1007/s00357-012-9115-2), [preprint](https://arxiv.org/abs/1206.1374) | Recognition of complete treelike/equidistant k-dissimilarities through local restrictions. | Does not supply the present sparse fixed-topology graph criterion. |
| [Rubei 2011](https://doi.org/10.1007/s00026-011-0118-1), [preprint](https://arxiv.org/abs/0712.3026) | Characterization of complete double/triple-weight tables; triple length is the semi-perimeter of pair distances. | The semi-perimeter identity is background, not a new theorem. |
| [Dress–Huber–Steel 2014](https://doi.org/10.46298/dmtcs.2078), [published PDF](https://dmtcs.episciences.org/2078/pdf) | Matroid of pairwise edge-weight lassos on an unrooted tree. | Lasso matroids are not new. The triple/equidistant gain-graph identification is the application claimed here. Full-text searches for higher-order dissimilarity/gain extensions found none. |
| [Zaslavsky 1991](https://doi.org/10.1016/0095-8956(91)90005-5); [Zaslavsky 2003](https://doi.org/10.1016/S0095-8956(03)00035-2), [author manuscript](https://people.math.binghamton.edu/zaslav/Tpapers/bg4.pdf), Sections 1–3 | Gain representations, rank n−b, frame-matroid bases and two-term equation geometry. | The kernel/basis algebra is classical and is proved self-contained here; no novelty claimed for it. |
| [Edmonds 1971](https://doi.org/10.1007/BF01584082) | Minimum-weight matroid basis by greedy selection. | Standard algorithm specialized and implemented with gain union-find. |
| [Huber–Kettleborough 2015](https://doi.org/10.1137/130927644) | Distinguished minimal topological lassos from pairwise data and cluster marker maps. | Different observation model; not a resolution of the sparse triple question. |
| [Huber et al. 2015](https://doi.org/10.1093/molbev/msv027) | LASSO heuristic and guarantees for rooted trees from incomplete pairwise distances. | No claim of a new unknown-topology/noisy-data algorithm here. |

Searches used exact title/DOI/ID and combinations of `k-dissimilarity lasso`,
`partial k-dissimilarities`, `lasso subtree weights`, `3-dissimilarity partial
equidistant`, `phylogenetic gain graph`, `lasso gain tree equidistant`, and
`three-way ultrametric partial`. The full-data and pairwise results above were
inspected to distinguish them from incomplete subtree-weight observations.

## Novelty claim and remaining work

The claimed contribution is the exact sparse rooted-triple gain representation,
its complete fixed-topology criterion/algorithm and anchor specialization, and
minimum-size binary weight/topology separation for every k ≥ 3. This combines
known algebra with a new phylogenetic application and a uniform construction.
We found no prior statement of these results, but novelty remains a claim for
review. Neither the broad question nor the general k ≥ 4 positive theory is
declared solved. The PR explicitly discloses all known results used.
