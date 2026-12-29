# Sharp noise bounds for reconstructing tree-like originating networks

For a finite TOM network, let λ be a lower bound on positive originating weights and ε a uniform bound on distance errors. With known root and a base of observations, 4ε < λ guarantees exact topology. A regular originating weight has error at most 2ε and a hybrid weight has error at most 3ε. The sharp support threshold is 6ε < λ. Explicit ambiguities attain the error bounds. The maximum number of vertices on m observed labels is 1 + binomial(m,2).

The source for willson2006.1 is a finite proper rooted TOM network. The base contains the root, all leaves and every vertex with one child. Additional observations and zero originating weights at hybrids are permitted. Distances are weighted symmetric differences of ancestor sets. Reconstruction takes cubic time and quadratic space in the base size with unit cost for arithmetic, comparisons and array access. The sharp size bound contradicts the linear estimate in Lemma 5.11. Theorem 5.10 about exact reconstruction is unaffected.

[Paper](../../../answers/packages/willson2006.1-robust-tom-completion/docs/paper.pdf) · [Proof map](../../../answers/packages/willson2006.1-robust-tom-completion/docs/FORMALIZATION.md)
