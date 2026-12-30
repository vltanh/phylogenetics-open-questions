# Verification scope

[Route ambiguity in rooted phylogenetic networks](paper.tex) uses a finite simple rooted DAG with topological vertex numbers. The [definitions](../lean/NetworkBalance/Defs.lean) enumerate paths from the root, including the length-zero path for a singleton. A complete path has the product of the reciprocal outdegrees before its final vertex.

[Paths](../lean/NetworkBalance/Paths.lean) proves normalization for sufficient path budgets, positive visits, the vertex-cost identity, conservation of flow and the forward entropy formula. [Flow](../lean/NetworkBalance/Flow.lean) sums the reverse entropy over incoming arcs, cancels the internal masses and derives the equality cases. The parent probabilities are the normalized incoming flows. A uniform backward choice agrees with this rule precisely at equal incoming flows.

[Verified](../lean/NetworkBalance/Verified.lean) gives the finite row identities, the tree and gall example and the feasibility theorem in the component model. The component model is explicit. Its identification with a class of unlabelled graphs is a separate graph-theoretic argument. The [proof map](FORMALIZATION.md) lists the comparison targets.

## Extremal manuscript

The [companion text](extrema.tex) uses the graph-to-block correspondence and discusses computation time. Its bounds for the star and reduced caterpillar and its greedy optimum, attainment and logarithmic estimates are outside the verified paper. The [proposed Lean statements](https://github.com/vltanh/phylogenetics-open-questions/blob/ee3a905fab9737463134668bde0c13a224c5f832/drafts/fischer2023-balance.8-network-balance/lean/NetworkBalance/Main.lean) specify these further targets. The caterpillar criterion needs reduced trees because subdivision can increase depths without changing route entropy. The optimization tests compare finite instances and use numerical logarithms.
