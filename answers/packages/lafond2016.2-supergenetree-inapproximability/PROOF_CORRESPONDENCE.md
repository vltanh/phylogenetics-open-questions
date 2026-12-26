# Paper–Lean correspondence

All declarations below are in the MinSGTGap namespace. The generated standalone Challenge and Solution reproduce the exact library signatures, including hypotheses and implicit type context.

| Paper statement | Lean declaration | Concrete bridge |
|---|---|---|
| Lemma 1 | anchors_iff_rootSplit | Arbitrary valid full tree and anchor triples, with no assumed split |
| Lemma 2 | stretch_frontier_cost | Literal prefix LCAs and local DL cost |
| Lemma 3 | completedTree_side_cost | Constructed dummy tree, two losses and joining duplication |
| Lemma 4 | side_frontier_colorable | Actual coloring function indexed by clades |
| Lemma 5 | exists_color_witness | Finite class trees, skeleton and full leaf partition |
| Theorem 6 | feasible_normalization | Pruning, child swaps and actual input-forest semantics |
| Theorem 7 | candidate_extraction | Smaller-frontier coloring and cost bound |
| Theorem 7, consequence | chromatic_lower_bound | Bound relative to any chromatic lower bound |
| Theorem 8 | coloring_upper_witness | Constructed feasible completion from any coloring |
| Theorem 9 | approximation_transfer | Comparison with every feasible witness; no assumed optimum |
| Exact gene count | feasible_gene_count | Exactly 2m+2K genes for every feasible candidate |

## Model alignment

Trees are ordinary finite binary trees with distinct genes. Validity is explicit. Species vertices are binary paths, so LCA is longest common prefix. The generic cost identities hold for any appropriate address map; the reduction uses the actual balanced species tree and its two stretched root edges.

FullFeasible includes coverage, validity, the fixed anchor triples, display of the actual dummy subtree by restriction, and all lifted graph triples. Its anchors are the side-zero gene of a chosen vertex and the top side-zero dummy, matching the paper.

The formal parameter is n with K=n+1. This enforces the nonempty dummy chains and is the only notational reparameterization.

## Explicit boundary

The N^(1−ε) complexity consequence combines the formal finite transfer with Zuckerman's external coloring theorem, a balanced binary species construction, polynomial-time implementation and logarithm absorption. Those background/computation arguments are explained in the paper; no Lean theorem about Turing-machine polynomial time is claimed.

The primary formal input includes D_K itself. Its replacement by all displayed rooted triples uses the standard determining-triples property of rooted binary trees. That corollary has the same feasible set and gene count but is not an additional standalone formal target.

All new finite reduction arguments are supplied as source proofs. No elaboration or kernel verification has been executed.
