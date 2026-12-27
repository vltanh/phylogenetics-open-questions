# Sub-3 branching for two arbitrary unrooted binary trees

[Kelk and Meuwese, Section 7.2](https://arxiv.org/pdf/2307.12176v2#page=32) ask whether ideas from their caterpillar algorithm can improve the general $O^*(3^k)$ algorithm. In Section 6.3.1 they exchange the singleton that joins a cherry for one nearer the cherry in the other tree.

[Mestel, Chaplick, Kelk and Meuwese](https://doi.org/10.1016/j.jcss.2026.103800) give a general $O^*(2.846^k)$ algorithm. In [the preprint](https://arxiv.org/abs/2409.18634v2), Theorem 10 uses branching on overlapping embeddings and decomposition on disjoint embeddings. Lemma 5 uses a local singleton exchange when the opposite cherry distance is four. Lemma 11 applies the general split rule to caterpillars to obtain $O^*(2.4634^k)$. The parameter may measure cuts or components, which differ by one and give the same exponential base.

The [draft analysis](../kelk2023.5-ordered-splits/docs/paper.pdf) uses the exchange with a common-split formula and shares calls among different overlap branches. Its [Lean proof map](../kelk2023.5-ordered-splits/README.md) includes the splitting-core weights and the numerical inequalities for the published bounds.
