# Hardness of species-tree inference from one complete multi-copy gene tree

Zhang's §2.1 allows several gene copies from a species, and uses L(G) for the **set** of labels. Section 5, p. 1690, asks about equal sets of taxon labels. The Max Cut gadgets of Theorem 4.1 have different supports. Here every species occurs in the sole input gene tree, and all species have exactly the **same number of copies**. The decision problem for this class is NP-complete. The construction needs repeated labels and leaves the complete one-copy version unresolved. [Zhang, pp. 1685–1687, 1690](https://doi.org/10.1109/TCBB.2011.83)

## Reduction

Start with the binary data arrangement problem. An unweighted guest tree H has its vertices injected into the leaves of a perfect binary host of height h = ceil(log₂ |V(H)|). The objective D is the sum of host distances across guest edges. This problem is NP-hard by Çela, Schauer and Staněk, Theorem 26, applied with d = 2. Add isolated vertices to the guest to make its vertex count n = 2ʰ, so placements are now bijections with unchanged objectives. Write m for its number of edges. [Çela, Schauer and Staněk, §2 and Theorem 26](https://arxiv.org/pdf/1512.08404)

Let B be any fixed rooted binary tree with one leaf for each vertex of the padded graph. Construct one gene tree by starting with B and repeatedly making the current tree and an extra subtree the two children of a new root. Use the following extra subtrees in any order.

- For every edge uv attach Q copies of the two-leaf cherry (u,v).
- For each vertex x attach M − Q deg(x) individual leaves labelled x.

Use Q = 2n² + 1 and M = Qmn + 2n² + 1. The number of extra occurrences of each vertex label is exactly M. All new spine roots subtend B, hence map to the species root. The gene has n(M+1) leaves and polynomial size, including the padding. The small instances with no guest edges are trivial.

For a candidate rooted binary species tree S on all n vertices, write d(x) for its root-to-leaf depth, l(u,v) for the depth of the least common ancestor and P(S) for the sum of leaf depths. Let b(S) be the ordinary MDC cost of B against S. Every species edge is used already by B. Under the LCA reconciliation, the added lineage contributions of an attached singleton sum to d(x). For an attached cherry they sum to d(u)+d(v)−l(u,v), counting the common ancestral path just once. The root of B and all added spine roots map to the species root. Summing gives the exact identity

    DC(G,S) = M P(S) − Q Σ_{uv∈E(H)} l(u,v) + b(S).

The inequalities 0 ≤ b(S) < 2n² follow by counting at most n lineages on each of fewer than 2n species edges. Also 0 ≤ Σ l(u,v) ≤ m(n−1). Thus improving integer P by one always takes precedence over the other two terms. The minimum of P for n = 2ʰ is nh and is attained exactly by the perfect shape. Indeed Kraft equality gives Σ 2^(−d(x)) = 1. Strict convexity of 2^(−t) gives P/n ≥ log₂ n, with equality only at equal depths.

On the perfect host l(u,v) = h − dist(u,v)/2. The species-tree score becomes

    DC(G,S) = Mnh − Qmh + Q D/2 + b(S).

All host distances are even. One step in the integer D/2 dominates the entire possible variation in b. Consequently any optimal species tree recovers an optimal placement. More explicitly, for an arrangement threshold K in the nontrivial range 0 ≤ K ≤ 2hm, use the MDC threshold Mnh − Qmh + Q floor(K/2) + 2n². A nonperfect species tree exceeds Mnh + 2n² by the bounds above (using n≥2 and m≥1); a perfect tree meets the threshold exactly when its placement meets K. The construction is a many-one reduction. Membership in NP follows by evaluating the LCA reconciliation on the proposed species tree.

## Scope and checks

This proves hardness even with the number of gene trees fixed at one, for multi-copy data with identical per-species sampling counts. For a single gene with unique labels the gene itself has cost zero. Establishing hardness for a *profile* of complete uniquely labelled genes would require another argument. PR 358 gives a parameterized algorithm for that profile, where the parameter is the total extra-lineage budget. [PR 358](https://github.com/vltanh/phylogenetics-open-questions/pull/358)

The executable check enumerates all rooted binary candidates on four or fewer labels and computes MDC directly by tracing gene edges under the LCA map. It compares that score with the identity above and tests recovery of graph arrangements on all four-vertex simple graphs. Run `python check.py` in this directory.

Çela, Schauer and Staněk proved the graph arrangement hardness result. Louxin Zhang posed the phylogenetic question and supplied the reconciliation model. The Formal Phylogenetics catalogue and its PR history provided the starting point. OpenAI Codex derived this reduction and prepared the check at the user's direction. The result awaits independent mathematical review.
