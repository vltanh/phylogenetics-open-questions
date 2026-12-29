# Model and published size estimate

[Willson (2006)](https://doi.org/10.1007/s11538-005-9044-x) asks about perturbations in the introduction on p. 923. Theorem 5.10 reconstructs a tree-like originating most recent common ancestor network from exact distances on a base including the known root.

In Section 5 the proper acyclic digraph has arcs exactly at covers of its ancestry order. Every nonempty set has a most recent common ancestor. Finiteness makes this equivalent to existence of binary meets. The tree-like property says that the meet of a triple equals one of its pairwise meets. The base must observe the root, each leaf and every vertex of outdegree one.

The root has zero weight. Each vertex with one parent has positive weight. A hybrid has precisely two parents, both of positive weight. Its own weight may be zero. Section 5 defines distance using the weighted symmetric difference of the ancestor sets, including the endpoints. These are the hypotheses in [Defs](../lean/TomCompletion/Defs.lean).

## Size

Lemma 5.11 on p. 942 asserts $|V|\le3|X|-2$. Take the nonempty integer intervals of a chain of size six, ordered by reverse inclusion, with an added root. An interval branches by dropping either endpoint. A parent extends the interval by one point on either side where possible. The full interval has the root as sole parent. Meets are interval hulls. Assign every nonroot vertex weight one. The root and singleton intervals form a base of size seven for a graph with 22 vertices, exceeding the proposed upper bound of 19.

[The general family](../lean/TomCompletion/Size.lean) attains the exact upper bound $1+\binom{|X|}2$. The manuscript gives a redundant arc produced by the suppression step in subcase (2a) of the published proof. The example concerns the size estimate. The reconstruction argument here has its own operation count and makes no inference about the runtime of the exact algorithm in Theorem 5.12.

The source question about identifying characters to discard from real data is separate from a bound on entrywise distance errors.
