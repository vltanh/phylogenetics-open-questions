# Selection, prior-work and model audit

Audit date: November 29, 2026. Question: `bordewich2016-reconstructing.3`.

## Selection decision

The 2016 maximum-taxon-subset question is ten years old and asks for an algorithmic result. An exact reduction from Vertex Cover settles its computational hardness, while the restricted input family and constructive tree witnesses make both directions accessible to independent checking. It was selected after the older NeighborNet algorithm route stalled and after excluding several questions with substantive repository attempts.

This is a claimed refinement and transfer of published ultrametric-outlier hardness, not a claim that the general outlier problem or the paired-point idea is new.

## Repository audit

Base: `vltanh/phylogenetics-open-questions`, `origin/main` commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The isolated worktree was created from this commit after fetching the accessible remote branches. The audit covered the main tree, fetched branch trees, reachable commit history, an earlier 286-PR all-state snapshot and the refreshed 100 most recent open/closed PRs (numbers 278–377 at the screening checkpoint). GitHub PR searches also covered the exact question identifier and `NetworkUPGMA`/ultrametric-subset terms. Final publication includes an additional recent-PR overlap check.

The final recent-PR refresh covered all 100 PRs numbered **350–449**, including
open and closed entries and their bodies. No matching attempt was found. This
overlaps the earlier 278–377 refresh, leaving no gap in the newly created PR
range. `repository-snapshot.json` preserves the final identifiers, titles,
states and head commits. The read-only query is included for reproduction.

A final pre-publication refresh covered PRs **438–457**, checking titles and
full bodies. No overlapping attempt was found; `publication-check.json`
records this final range and the eight entries created after the prior snapshot.

Representative history searches, run from the repository:

```sh
git log --all -S 'bordewich2016-reconstructing.3' --format='%h %s' -- '*.md' '*.tex' '*.lean'
git log --all -G 'ultrametric.*(outlier|deletion)|largest subset.*tree-child|binary-ultrametric' --format='%h %s' -- '*.md' '*.tex' '*.lean'
git log --all --name-only --format=
```

The first two returned no commits. The path inventory was filtered for the question family and network-ultrametric-subset terms; no prior result directory or substantive approach was found. Searches of PR titles and bodies likewise found no attempt at this question. The catalogue row itself is preserved in `source-question.tsv`. This is a bounded, documented search, not a guarantee about inaccessible or unindexed work.

## Original model checked

1. **Bordewich and Tokac (2016),** *An algorithm for reconstructing ultrametric tree-child networks from inter-taxa distances*, Discrete Applied Mathematics 213, 47–59. [DOI](https://doi.org/10.1016/j.dam.2016.05.011). The question is in Section 6, page 58. The author manuscript is indexed at the [Durham repository](https://durham-repository.worktribe.com/OutputFile/1382204).
2. **Nihan Tokac's Durham thesis,** Chapter 2 network definitions, Chapter 4 NetworkUPGMA, and Question 5.2.3 in Chapter 5. [Thesis PDF](https://etheses.durham.ac.uk/id/eprint/11768/1/N.Tokac_PhD_Thesis.pdf). This accessible author source was used to check the exact path, weight, ultrametric and realization definitions when the journal-manuscript endpoint was unavailable. The thesis explicitly distinguishes the 2006 galled-network model from the exact set model.

The intended network is a finite rooted binary DAG, all vertices reachable from the root, reticulations of indegree two and outdegree one, and tree vertices of indegree one and outdegree two. Every nonleaf has a tree-vertex or leaf child. Arc weights are nonnegative, with strictly positive tree arcs. Every directed root-to-leaf path has the same weight. For a pair of taxa, the data are the **entire set** of lengths of simple up-down paths, not the minimum, maximum, average, one selected path, or the multiset counting repeated lengths.

The reduction needs only a broader DAG model for necessity and supplies positive rooted binary trees for sufficiency. It therefore handles the source's tree-child, positivity and exact-set requirements. It does not silently allow zero-length binary refinements of a multifurcation.

## Prior results and the exact difference

| Source | Established result | Relation to this draft |
| --- | --- | --- |
| Chan, Jansson, Lam and Yiu, JBCB 2006, Section 4 | NP-hardness of the largest submatrix satisfying an ultrametric galled network | Page 809 defines satisfaction by existence of one evolutionary path of the required length. Other lengths are allowed. This is a different observation model, and the restriction to galled networks does not by itself prove hardness for larger classes. |
| Sidiropoulos and Wang, arXiv 2015, Appendix B.2 | Exact paired-point reduction from Vertex Cover to ultrametric outlier deletion | Supplies the pairing, projection of deleted points, and three-point obstruction framework. Its surviving groups coalesce at one height, so its tree representation can be nonbinary. |
| Sidiropoulos, Dingkang Wang and Yusu Wang, SODA 2017, Theorem 7.2, p. 685 | Published version of the ultrametric reduction and conditional approximation hardness | The full proof was read; it uses the same common-height gadget as the preprint. The draft credits all three authors and the final publication. |
| Present draft | Strictly increasing coalescence heights, positive binary tree witnesses, and the actual singleton-network necessity proof | Establishes the exact equality with Vertex Cover under the original 2016 model, for strict integer metrics of aspect at most 5/4. |

Primary source links:

- Chan et al., [author PDF](https://www.df.lth.se/~jj/Publications/dist_ugn7_JBCB2006.pdf), [DOI](https://doi.org/10.1142/S0219720006002211). Preliminary MFCS 2005 version: [DOI](https://doi.org/10.1007/11549345_20).
- Sidiropoulos and Wang, [arXiv:1508.03600](https://arxiv.org/abs/1508.03600).
- Sidiropoulos, Wang and Wang, [published DOI](https://doi.org/10.1137/1.9781611974782.43), [author publication list](https://sidiropo.github.io/papers_by_subject.html). The published Theorem 7.2 proof was inspected in an author-uploaded full-paper copy as well as the preprint.
- Karp, *Reducibility among combinatorial problems*, [DOI](https://doi.org/10.1007/978-1-4684-2001-2_9), provides the standard Vertex Cover complexity source. That general complexity result is cited, not re-proved in Lean.
- Khot and Regev, *Vertex cover might be hard to approximate to within 2−ε*, [author PDF](https://cims.nyu.edu/~regev/papers/vc_hard.pdf), [DOI](https://doi.org/10.1016/j.jcss.2007.06.019), provides the conditional approximation lower bound transferred by the cost-preserving maps. The Unique Games Conjecture is an explicit hypothesis of that consequence.

The 2015 arXiv landing page uses the singular title *Metric embedding with outliers*; the PDF heading uses *Metric embeddings with outliers*. The bibliography follows the arXiv metadata, and separately cites the final three-author 2017 publication.

The relevant geometric difference is concrete. The earlier gadget has within-pair distance `2ν`, cross-group distance `1`, and edge-pair distance `1−ν`. Three surviving anchor leaves from different groups are equilateral, which a positive rooted binary ultrametric tree cannot realize. Here cross-group distances are `4n+max(i,j)`, with one-based indices. After the normalized cover deletion, every distinct triple is resolved and an explicit binary caterpillar realizes the data. Raising all groups to one common height would lose this feature.

## Additional literature search

Searches used both web search engines and exact source reading, with combinations of:

```text
"Bordewich" "Tokac" "largest subset"
"Bordewich" "Tokac" "subset" distance sets
"ultrametric" "binary" "outliers" "vertex cover"
"binary ultrametric" "deletion"
"tree-child" "taxa" "subset" "NP-hard" distances
"ultrametric galled" "largest submatrix"
```

The search found related tree-containment, tree-child inference, metric-embedding and distance-matrix papers, but no verified publication settling the positive-binary exact-set transfer established here. A search-index lead titled *A 5/2-Approximation for Weighted Ultrametric Embedding with Outliers* (reported arXiv:2609.35235) was found on secondary indexes; the official arXiv abstract/full-text endpoints could not be retrieved during this audit. No mathematical assertion or novelty claim in the draft relies on that unverified lead. In particular, the draft does not claim a new approximation algorithm or a best known approximation ratio for general ultrametric outliers.

## Excluded and stopped routes in this continuation

- **NeighborNet weighting:** an exact sparse dual permits constant-size coordinate updates, but the attempt did not establish a generally faster optimizer. Cyclic descent stalled on noisy-star benchmarks, and adjacent four-point Dykstra updates have prior art in Hütter–Mao–Rigollet–Robeva, *Estimation of Monge Matrices* (2019), Section 4.1, Algorithm 4. The previously published spectral/certificate result remains **Partial** for the broader weighting question. Its stopping record is maintained with that question.
- **Kannan 2014 augmentation:** excluded because commit `2bc64f3e` in `NETWORK_ESTIMATION_ROUND2.md` already contains the relevant nonroot free-branching-vertex augmentation route. Its softwired-parsimony question is also covered by the 2015 Fischer–van Iersel–Kelk–Scornavacca hardness theorem for binary tree-child time-consistent networks; the binary-character hardwired case already has a min-cut solution. Repeating these would violate the prior-attempt exclusion.
- **Keijsper 2014 quartet closure:** the original source already proposes linear closure through `U(Q+q)=U(Q)`. A generic semantic-closure or exponential-output observation would not settle its specific disjunctive local rules. No new theorem was established, so this route was parked.
- **Pardi 2015 canonical forms:** excluded because the repository already has a stopped canonical-form attempt in PR #99.

The current question was advanced because its model obstacle could be removed by a concrete mathematical construction, producing an exact hardness result rather than an unsupported general algorithm claim.
