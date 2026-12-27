# Literature and repository audit

Audit conducted 2026-11-29–30. Base repository commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Exact catalogue scope

`questions.tsv` asks: “How fast does the size of the polytopal complex of NJ optimality regions grow with n?” The row `eickmeyer2008-geometry.3` already has status **partial**. Its note distinguishes the known global full-dimensional-cone count `n!(n−1)!/(3·2^n)` from the per-topology count and full face structure.

This package addresses the per-topology counting part. It does not settle the full face structure, spherical volumes, or the adjacent `eickmeyer2008-geometry.2` efficient boundary-distance problem. NJ cones need not form a fan, so “size of a polytopal complex” must not be silently identified with a cone count.

## Primary sources read

| Source | Exact relevant material | Consequence for this package |
|---|---|---|
| [Eickmeyer–Yoshida (2008), The Geometry of the Neighbor-Joining Algorithm for Small Trees](https://doi.org/10.1007/978-3-540-85101-1_7); [author preprint](https://arxiv.org/abs/0908.0098) | Section 6, Question 2, pp. 94–95 | Original growth/confidence question. Fixed-trace margins alone would not answer the topology-union boundary problem. |
| [Eickmeyer, Huggins, Pachter & Yoshida (2008)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2430562/) | NJ cone geometry and failure of the fan property | Do not infer a face complex or convex topology region from our count. |
| [Davidson–Martín del Campo (2020)](https://www.frontiersin.org/journals/genetics/articles/10.3389/fgene.2020.584785/full); [PMC full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7652933/) | Definition 3.1, Theorem 3.3, Problem 3.5 | Agglomeration orders label internal vertices with `1,…,n−3,∞`, increasing toward `∞`. Two orientations of the final internal pair determine one cone. Problem 3.5 asks for the fixed-tree count. |
| [Gao–Peng (2021), Counting shellings of complete bipartite graphs and trees](https://doi.org/10.1007/s10801-020-00965-0); [final arXiv version](https://arxiv.org/pdf/1809.10263); [MIT author manuscript](https://dspace.mit.edu/entities/publication/62727fc5-857c-4236-b4b7-33a8e732badd) | Proposition 3.4, Corollary 3.5, Proposition 3.6, Example 3.7, Theorem 3.8 (numbering in arXiv v2) | Rooted hook lengths, adjacent-root ratio, half-sum shelling count, path count, and degree-product lower bound are published. The rooted formula is itself credited there to Knuth. |
| [Shah–Zaman (2011), Rumors in a Network: Who's the Culprit?](https://doi.org/10.1109/TIT.2011.2158885); [MIT record](https://dspace.mit.edu/entities/publication/4237f531-2bb9-400c-90c6-a55add1efe3c); [author PDF](https://devavrat.mit.edu/wp-content/uploads/2017/10/Rumors-in-a-network-whos-the-culprit.pdf) | Permitted permutations, rumor-centrality rooted product formula and linear arithmetic rerooting | The root-count computation and its arithmetic-operation bound have established prior literature. The opposite order convention is related by reversing a history. |

The Gao–Peng article was published online in 2020 and in Journal of Algebraic Combinatorics 54 (2021), 17–37. Its 2018 SPUR precursor was used only to locate the result; this package cites the joint final paper. The Shah–Zaman DOI and publication data were checked against the MIT author record.

## Novelty assessment

The numerical counting subproblem is **literature-resolved after the explicit correspondence**: an NJ pruning history is the reverse of an edge shelling of the internal skeleton. Consequently the desired half-sum count is an application of Gao–Peng's formula; its rooted dynamic program is also rumor centrality. No claim of a new general hook-length formula, shelling-count formula, rerooting method, or extremal-tree theorem is warranted.

The package's contribution is to make the NJ identification and exact final-pair quotient explicit, provide terminal-edge counts and an implementable uniform combinatorial sampler, construct strict metric witnesses with literal NJ `Q` scores, and align these arguments with an independently stated formal draft. The search did not locate a source explicitly presenting this complete NJ application. That is a bounded search result, not a proof of historical priority.

Searches included combinations of “neighbor joining fixed tree number cones,” “agglomeration orders Problem 3.5,” “NJ cone shelling internal tree,” “tree shelling hook length,” “rumor centrality rerooting,” and the exact article titles, followed by the primary sources above. The 2020 paper's citations and the Gao–Peng final publication were inspected for overlap. Both available web search engines were used to resolve source and bibliographic gaps.

## Repository screening and exclusions

The coordinated repository audit enumerated **all 286 PRs**, open and closed, through #286, comparing titles and bodies with all 131 theoretical `Distance-based inference` question identifiers. It searched current main directories, related terms, issues, and branch names. A fresh final query found no prior PR for `eickmeyer2008-geometry.3`; the fully paginated `eickmeyer` branch search found only the existing radius work. See `SELECTION.md` for the shared record.

- [PR #139](https://github.com/vltanh/phylogenetics-open-questions/pull/139) treats `eickmeyer2008.2`, a six-taxon NJ Euclidean radius question. Its contribution differs from this fixed-topology cone count; it was excluded from new work.
- [PR #173](https://github.com/vltanh/phylogenetics-open-questions/pull/173) already treats `denis2003.2` on nonbinary minimum evolution. That initially considered question was abandoned as soon as the exact-ID search found the PR.
- `eickmeyer2008-geometry.2` was parked: a distance to one execution cone's boundary need not be the distance to the boundary of the whole topology region, and generic exponential enumeration would not satisfy the intended efficient-algorithm aim.
- `rzhetsky1992.1` is answered in the published [Rzhetsky–Nei (1993) paper](https://academic.oup.com/mbe/article/10/5/1073/1037508), as recorded in the shared audit. It is not a new result of this research round.

No catalogue row is edited in this PR. Its scope is one directory for one question. No source author was contacted, and no author endorsement is claimed.
