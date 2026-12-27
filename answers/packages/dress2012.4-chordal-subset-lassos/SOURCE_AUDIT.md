# Source and prior-work audit

Audit date: 2026-11-30. Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Original question

Dress, Huber and Steel, *‘Lassoing’ a phylogenetic tree I: basic properties, shellings, and covers*, Journal of Mathematical Biology 65 (2012), 77–105; DOI [10.1007/s00285-011-0450-4](https://doi.org/10.1007/s00285-011-0450-4).

The final question on p.105 asks which subset families induce cords that lasso a fixed tree, at least for binary trees, and singles out quartet families. [Author-hosted full text](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/lasso.pdf) was read directly. Section 7 defines ordinary covers and triplet covers; Corollary 1 gives coverage necessity; Theorem 1 gives the linear dimension bound; Theorem 6 gives shelling-to-strong-lasso. These are cited background.

## Literature checked

| Source | Relevant established result or limitation |
|---|---|
| [Huber–Steel (2014)](https://ueaeprints.uea.ac.uk/id/eprint/48511/1/huber_steel_may_17_2013.pdf) | Section 2.5 states ordinary coverage necessity and insufficiency; stable triplet covers have shellability. The 2d-tree concept is existing. |
| [Huber–Moulton–Steel (2017)](https://doi.org/10.1007/s00285-017-1117-6) | Minimum triplet covers are characterized by 2-trees and are shellable. This is not the chordal ordinary-cover characterization proved here. |
| [Grünewald–Huber–Moulton–Steel (2018)](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/combinatorial_properties.pdf) | Published general triplet-cover reconstruction and structural results. Our proof supplies direct shelling extraction in the chordal class. |
| [Huson–Nettles–Warnow (1999)](https://csaws.cs.technion.ac.il/~moran/COURSES/papers/Huson%26disk-covering99.pdf) | Lemma 2 uses chordal elimination. Theorem 4 reconstructs topology from correct maximal-clique subtrees when every short quartet is present. That hypothesis requires four-cliques and is stronger than ordinary branch-pair coverage. |
| [Guénoche–Leclerc–Makarenkov (2004)](https://doi.org/10.1016/S0012-365X(03)00294-2) | Existing matrix-completion algorithms on 2-trees/2d-trees. Publisher abstract and author-hosted indexed text checked; full PDF retrieval failed at two mirrors. No general chordal cover equivalence was identified in the accessible material. |
| [Tarjan–Yannakakis (1984)](https://doi.org/10.1137/0213035) | Standard maximum cardinality search and chordal recognition. Credited input, not a new graph algorithm. |
| [Huber–Popescu (2013)](https://pubmed.ncbi.nlm.nih.gov/23381929/) | Rooted equidistant lasso characterizations have different hypotheses. They do not settle the unrooted proper-weighted problem. |

Searches combined “chordal”, “simplicial”, “perfect elimination”, “cover”, “triplet cover”, “lasso”, “tree metric”, and “partial distances”, using both search systems and primary sources. The relevant original and follow-up lasso PDFs contain no chordal characterization. No claim is made that this search proves novelty exhaustively.

## Repository audit

The global live audit snapshot contained 375 PRs and 408 branches, with unchanged base main. Exact-ID title/body and branch searches for `dress2012.4` were empty. Semantic searches covered fixed-tree lassos, subset/clique unions, chordal graphs, and triplet covers. The following overlaps were expressly excluded from novelty:

- [PR #109](https://github.com/vltanh/phylogenetics-open-questions/pull/109): rooted unknown-tree child-edge/root-degree and minor-characterization setting.
- [PR #320](https://github.com/vltanh/phylogenetics-open-questions/pull/320): strict 2-tree decomposition obstructions for sparse triplet-cover graph realization, not a fixed-tree chordal sufficient condition.
- [`huber2017-minimum.1-minimal-triplet-cover-graphs`](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/huber2017-minimum.1-minimal-triplet-cover-graphs): graph realization and the published Hall-median criterion. No chordal ordinary-cover characterization was found.
- [PR #199](https://github.com/vltanh/phylogenetics-open-questions/pull/199) and [PR #312](https://github.com/vltanh/phylogenetics-open-questions/pull/312): special quartet compatibility/uniqueness results, not observed-distance lassos.

The final refresh at 04:56:40 UTC covered **456 PRs and 488 branches**, with main unchanged. It again found zero exact Dress question hits and zero chordal/simplicial/perfect-elimination/ordinary-cover semantic hits in all PR titles and bodies, and no corresponding branch. The machine-readable record is `checks/publication_audit.json`. No existing question directory is modified.

## Status and originality boundary

The new claims are the all-size chordal coverage equivalence, tight shellable extraction from every chordal cover, its concrete fixed-tree recognizer, and the quartet-family extension illustrating the nonchordal boundary. Standard lasso, shelling, metric and chordal results remain explicitly credited. The full question is **Partial**, not marked solved.
