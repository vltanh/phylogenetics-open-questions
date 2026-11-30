# Selection and literature record

Audit date: 2026-11-29 (user timezone). Starting main revision:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The root audit inspected 308 remote branch trees and 286 all-state pull-request descriptions.
The exact ID `francis2018-identifiability.4` had no matching previous directory or PR.
Searches also used `francis2018-identifiability`, `converse`, and `embedded spanning tree`.

## Selected source

Andrew Francis and Vincent Moulton, *Identifiability of tree-child phylogenetic networks under
a probabilistic recombination-mutation model of evolution*, Journal of Theoretical Biology
446 (2018), 160–167. DOI: https://doi.org/10.1016/j.jtbi.2018.03.011.
Author preprint: https://arxiv.org/abs/1712.04223.

Checked the full author PDF, especially Sections 2–3, Section 5's model domain, Corollary 6.2,
and Section 7's question. The definitions matter:

1. Binary finite acyclic rooted network, root outdegree two.
2. A switching removes one incoming arc at each reticulation, independently.
3. Embedded spanning trees retain every vertex, including degree-two vertices.
4. `X`-trees are unrooted and have leaf set exactly `X`. The convention exempting an
   outdegree-one *rooted* root from being called a leaf does not apply after directions are removed.
5. Corollary 6.2 assumes all embedded trees are `X`-trees and full switching support size `2^r`.
6. Theorem 3.5 already proves reconstruction for tree-child networks.

The omitted converse to the source's domain lemma is a direct parent-choice argument.
Combining it with Theorem 3.5 answers the literal question. The fixed-reticulation-count
and full-cardinality assumptions are unnecessary for this converse, because isomorphism
itself implies them. No genericity restriction is added.

## Excluded repository overlap

- PRs #27 and #39: `francis2018-identifiability.3`, heterogeneous switching and hidden-state
  identification; do not duplicate these results.
- PR #27: `kaehler2017.1`, nonidentifiable strand-symmetric fibres, and `durden2019.3`.
- PR #42: `mcgahan2016.4`, with the `.3` asymptote question as a corollary.
- Main already contains the gamma/covarion packages; these were excluded at selection.

## Literature answer found while selecting

The triangle JC stochastic-image/fibre route for `gross2017.1` / `.5` was independently
derived and then rejected as already present in:

Bryan Currie et al., *Semialgebraic Conditions for Identifying Triangles in Phylogenetic
Networks*, arXiv:2606.26673 (25 June 2026), https://arxiv.org/abs/2606.26673.
The full PDF was read. Theorem 3.1 gives the exact positive three-leaf JC triangle images;
Section 3.1 and Lemma A.3 give numerical nonidentifiability and the reduced fibres.
Theorem 3.5 and the intersection analysis establish open identifiable and ambiguous regions.
No novelty is claimed for those statements. Broader network numerical identifiability remains
open, so that paper does not settle all of `gross2017.5`.

## Remaining work

The requested literal converse is resolved at paper level by published work plus the displayed
local argument. A broader converse after pruning unobserved dangling parts belongs to an
extended model and is not answered here. Full Lean formalization of the original graph
reconstruction theorem is also outside this package. This is a credited source-question
closure, not a claim to have discovered a new reconstruction algorithm.
