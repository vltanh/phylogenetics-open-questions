# Sources and verification

Reichling, van Iersel and Murakami ask in Section 5, p. 33 for a semi-binary extension of the binary orchard representation. Section 2 permits arbitrary root outdegree of at least two, with a singleton exception, and distinguishes stacks from semi-binarity. Their Theorem 1 uses the indegree-modified path counts for the stack-free class. [Reichling, van Iersel and Murakami](https://doi.org/10.1016/j.aam.2025.102953)

Cardona et al. count the total paths to reticulations. Their arXiv Section 4 stores rows for tree vertices and leaves while omitting reticulations and the planted root. Theorem 13 covers binary orchards. The weighted representation uses all vertices and an endpoint weight of indegree minus one. A root-child bit identifies higher-degree root moves. [Cardona et al.](https://doi.org/10.1109/TCBB.2024.3361390) [Theorem-numbered manuscript](https://arxiv.org/abs/2302.10015)

Reichling et al.'s Fig. 1 has equal network sizes and different reticulation counts. After attaching a common stem, the tree-and-leaf projection has different cardinalities. The separate orchard pair in the manuscript has equal reticulation counts, equal tree and leaf rows including the unweighted reticulation coordinate, and distinct reticulation indegrees at a fixed leaf. Its two complete reduction sequences certify their orchard status. [Companion construction](https://github.com/vltanh/phylogenetics-open-questions/blob/838b4068827f9bcd7564d7721a18b7f058aa295b/answers/packages/reichling2026.3-orchard-mu-collision/docs/paper.tex)

Adding a unary stem gives the root convention of Janssen and Murakami. Their Proposition 1 and Theorem 1 justify the greedy decoder by reduction-order independence. Strong encoding uses a fixed complete reduction sequence on the orchard side and the corresponding matched moves on its competitor. [Janssen and Murakami](https://doi.org/10.1016/j.tcs.2020.12.031)

The checker evaluates the collision with the tree-and-leaf projection, direct graph reductions and labeled isomorphism. Its fixtures include stacks, multifurcating roots, binary roots with no stored root-child bits and leaf labels that coincide with the pattern used for generated internal names. Lean verifies the terminal reticulation row and the local endpoint weight identity. The graph transport and inverse reconstruction arguments are in the manuscript.

The-Anh Vu-Le directed the research.
