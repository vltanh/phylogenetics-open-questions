# Source and selection audit

Reviewed 29 November 2026. This is a focused source audit, not a systematic review or certification of novelty.

## Selected question: `gambette2012-quartets.1`

**Primary source:** Philippe Gambette, Vincent Berry and Christophe Paul, *Quartets and Unrooted Phylogenetic Networks*, JBCB 10(4), 1250004 (2012), [DOI](https://doi.org/10.1142/S0219720012500047), [author manuscript](https://igm.univ-mlv.fr/~gambette/2010GambetteBerryPaul.pdf).

- Definition 2 specifies an unrooted graph with degrees one and three; the level bounds feedback edges per maximal bridgeless component.
- Definitions 3–4 identify quartet consistency with two vertex-disjoint paths. This is the observable implemented here.
- Theorem 3 obtains the fifth-power enumeration bound by running a two-disjoint-path test separately for every quartet.
- Section 8 asks whether preprocessing can give a fourth-power bound, and already describes cubic generators with `2k−2` vertices. Generator decomposition is background, not a new result of this package.
- The source's input restrictions do not prevent arbitrary chains of two-port blobs. The package keeps the literal vertex count `N` distinct from the taxon count `n`; it does not silently assume `N=O(n)`.
- Our implementation also accepts triangles, a mild extension of the source's convention.

## Prior general algorithms and novelty limit

Guillaume Bagan, *MSO Queries on Tree Decomposable Structures Are Computable with Linear Delay*, CSL 2006, pp. 167–181, [DOI](https://doi.org/10.1007/11874683_11), gives enumeration results for fixed MSO queries on bounded-treewidth structures. For fixed-size outputs this provides constant delay.

Antoine Amarilli, Pierre Bourhis, Louis Jachiet and Stefan Mengel, *A Circuit-Based Approach to Efficient Enumeration*, ICALP 2017, [primary proceedings page and PDF](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2017.111), explicitly recovers constant-delay MSO enumeration for first-order free variables on bounded-treewidth structures.

A fixed-level network has bounded treewidth: removing at most one endpoint of each edge of a feedback-edge set leaves a forest, and blobs are joined along bridges. Existence of two disjoint vertex sets connecting specified endpoints is MSO expressible. Consequently the fixed-level enumeration bound follows abstractly from established results. This application is our inference, not a new general theorem. The package makes **no first-existence claim** and does not certify that the exact elementary signature table is historically new.

The explicit result here is an end-to-end generator-side lookup algorithm with elementary dependence `O((1+k)^5 4^k)`, constant-time random queries, optional literal reduction certificates, and matching graph-rule proof drafts. A bound uniform in unbounded `k` remains outside the result, so the catalogue status is partial.

Keijsper and Pendavingh, *Reconstructing a Phylogenetic Level-1 Network from Quartets* (2014), [DOI](https://doi.org/10.1007/s11538-014-0022-z), [author/institutional manuscript](https://pure.tue.nl/ws/portalfiles/portal/3904790/581045313964436.pdf), addresses reconstruction from quartet input, including dense-input algorithms. It does not supply the generator table developed here; this package does not claim a reconstruction result.

## Candidate rejected before implementation: `willson2013.3`

The original question asks for extension to hybrid indegree three or more, mentioning absent explicit weight formulas even with equiprobable inheritance. Source: Stephen J. Willson, *Reconstruction of Certain Phylogenetic Networks from Their Tree-Average Distances* (2013), [DOI](https://doi.org/10.1007/s11538-013-9872-z), Section 8(c). The model observes the root as part of its base set, has zero incoming hybrid arc lengths, and uses expectations of displayed-tree path distances.

Existing repository work already substantially covers the weight-formula aspect:

- [PR 16](https://github.com/vltanh/phylogenetics-open-questions/pull/16), directory `willson2012.1-hybrid-indegree`, supplies all-degree formulas for every supplied normal graph with known positive inheritance, including equiprobable inheritance. It also gives observed-rank and private-fork sufficient conditions for unknown inheritance.
- [PR 20](https://github.com/vltanh/phylogenetics-open-questions/pull/20), directory `willson2012.1-multiparent-distance-fibres`, adds arbitrary-upstream-scaffold formulas and exact local parameter fibers.
- The adjacent sampling issue `willson2013.2` is already occupied by [PR 24](https://github.com/vltanh/phylogenetics-open-questions/pull/24).

Producing another higher-indegree weight formula would duplicate those results. Unknown-topology reconstruction for arbitrary indegree would be a different and substantially harder extension. No duplicate Willson package was created.

## Formalization boundary

The Lean code proves literal graph relations for bridge gluing and degree-two suppression, not an assumed correct quotient oracle. The central-blob theorem is a proof for an actual core with four attached connected graphs. Reduction traces require actual adjacency-level operations or adjacency-preserving bijections. The finite subset theorem proves correctness of its mathematical acceptance condition.

The extraction of the blob tree/generator, the standard tree center dichotomy, graph-to-count extraction, the Python parser/BFS and operation counts are not formalized. The complete source drafts have not been compiled, kernel checked, NanoDa checked, or run through Comparator. Every numbered manuscript statement is one of the 15 explicit Palomar targets. No external submission was attempted.
