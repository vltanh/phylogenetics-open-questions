# Source audit

[Stephen J. Willson, Reconstruction of certain phylogenetic networks from the genomes at their leaves](https://doi.org/10.1016/j.jtbi.2008.02.015), *Journal of Theoretical Biology* 252 (2008), 338–349.

## The recognition problem

Section 5, p. 348, identifies detection of a hybrid $x$ and its parents $p,q$ in the base set as a difficult step of Theorem 4.1. The [catalogue question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/willson2008.2.json) concerns a criterion that can relax (A5) through (A8). The [manuscript](docs/paper.pdf) treats recognition of sampled triples. A table can admit incompatible assignments of parents, so the criterion includes a test for ambiguity.

| Primary source | Mathematical use |
| --- | --- |
| Section 2, pp. 339–341 | A base set contains the root, leaves and unary vertices and may contain other vertices. There are no redundant arcs. Normal paths may be trivial and may start at hybrids. A normal network supplies such a path to the base set from each vertex. |
| Section 2, (SH1) through (SH5) | Each mutation has a unique origin. All mutations survive normal edges. At a hybrid the parental contribution is the intersection of the parent and child genomes. In particular (SH5c) preserves the parent’s own originating mutations. |
| Theorem 3.1, Lemmas 3.2 and 3.3 | On a given graph the observed genomes determine all genomes. The lemmas establish distinct normal endpoints and their most recent common ancestor when a child is normal. The manuscript derives the origin directly from each observed support and reconstructs the carrier set by normal paths. |
| Section 4, Theorem 4.1 and Lemmas 4.3 through 4.15 | Willson's stem is the private set when there are at least three samples. The terminal step uses empty stems, uniqueness of a covering pair and losses from each parent, under the full reconstruction hypotheses. |
| Figure 3 and Section 5 | Different networks can explain the same observations when (A6) fails. Proposition 9 specifies which apparent parent can be hidden behind an observed normal descendant and checks further obstructions to recognition. |

## Scope of the answer

Theorem 6 recognizes a sampled triple directly from an isolated crossing under (A1) through (A4). Theorem 8 characterizes a fully transmitting terminal configuration under activity, a consequence of (A5) given (A1) and (A4). This excludes the losses required by (A7) at that event. Theorem 12 tests all explanations under (A1) through (A4), including cases in which the simple tests are inconclusive.

Proposition 9 records strictly increasing times with equal times for co-parents in the hidden-parent example. The formal assertion is the explicit temporal condition. Neither the recognition criteria nor the ambiguity conclusion requires a general equivalence with the pseudocycle condition (A8). The example violates (A6) because the hidden grandparent has only a hybrid child besides the parent in question.

## Related models

[Willson's work on normal networks](https://doi.org/10.1007/s11538-009-9449-z) relates normality to uniqueness on a given topology and studies size bounds. Lemma 11 uses the indegree restriction and the number of distinct observed mutation supports to bound the graph search. [Baroni and Steel](https://doi.org/10.1007/s00026-006-0271-0) study accumulation phylogenies where signals pass to all descendants. The witness arguments here permit losses at hybrids. [Willson's reconstruction from distances](https://doi.org/10.1007/s11538-007-9232-y) uses pairwise distances and mutation weights. The data here are the binary characters themselves.
