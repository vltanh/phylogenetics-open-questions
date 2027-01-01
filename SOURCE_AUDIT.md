# Source scope and priority

## The problem

Chor and Tuller define the shared binary flip model in [Section 3, pp. 726–728](https://www.cs.tau.ac.il/~tamirtul/Selected_publications/JACM2006.pdf#page=5). The likelihood sums over all ancestral assignments. The uniform root factor is dropped in the text following equation (1) and displayed again in equation (2). [Section 6, p. 743](https://www.cs.tau.ac.il/~tamirtul/Selected_publications/JACM2006.pdf#page=22) asks about a constant approximation over topologies and discusses the fixed-topology problem separately. [Roch, Section 2, equation (1) and Theorem 1](https://arxiv.org/pdf/math/0504378#page=2) states the modified scale and proves a hardness gap on that scale.

The algorithm uses the closed interval in the question, exact leaf states and independent sites with a shared transition on each edge. Identity edges are admissible. The objective is the negative log likelihood with or without the root term. A multiplicative loss bound does not give the same multiplicative bound on probabilities.

## Closest results

[Chor and Tuller, Section 3.3, Lemma 3.16 and Corollary 3.17](https://doi.org/10.1093/bioinformatics/bti1027) obtain a sparse regime result conditional on optimal fitting. [Elias and Tuller, Section 4.2](https://www.cs.tau.ac.il/~tamirtul/Pub/AML.pdf#page=8) use the spanning tree, its binary realization and the tour for the most likely ancestral assignment. [Semple and Steel, Theorem 3.2](https://doi.org/10.1016/S0196-8858(03)00098-8) give the circular order property. [Tuffley and Steel, Section 6.4](https://doi.org/10.1007/BF02459467) study parsimony limits with constant-site padding.

[Foroughmand-Araabi and Goliaei, Appendix B](https://arxiv.org/pdf/2611.15784v1#page=18) obtain factor four for the fitted spanning tree on binary marginal data. Their [Appendix C.2 and Corollary 10](https://arxiv.org/pdf/2611.15784v1#page=23) give clipping and a restricted Steiner construction using ancestral costs. Their marginal factor is $2\log 4+\varepsilon$ for fixed alphabet size and accuracy. This answers the existence question. Their [Lemma 3](https://arxiv.org/pdf/2611.15784v1#page=6) uses posterior conditional entropy on a tree.

The [article](docs/paper.pdf) assigns costs directly from the marginal loss. The same edge prices suffice for all terminal restrictions, so partially selected components remain usable after graph optimization. The argument gives a sharp worst-case factor for pair fitting and a transfer of graph approximation ratios for general components. It supports binary pattern counts. The doubly stochastic extension keeps the alphabet fixed.

## Graph inputs

[Traub and Zenklusen, Section 7.1](https://doi.org/10.1145/3722101) attribute the restricted upper bound to [Du, Zhang and Feng](https://doi.org/10.1109/SFCS.1991.185402). [Borchers and Du](https://doi.org/10.1137/S0097539795281086) give tight ratios. The power-of-two cover is proved directly in the article. [Byrka, Grandoni, Rothvoß and Sanità, Theorems 1 and 3 and Section 6](https://people.idsia.ch/~grandoni/Pubblicazioni/BGRS12jacm.pdf) supply the restricted-tree comparison and deterministic graph algorithm. Their graph guarantee suffices for the stated unconditional numerical bound.

[Li, Zeng, Zhang and Zhang, Theorem 1.1](https://arxiv.org/pdf/2612.27841v1#page=2) state a graph factor of 1.288. The corresponding application depends on that preprint. The graphs in the reduction have positive rational prices. Duplicate edges can be replaced by a cheapest representative. No graph approximation algorithm is implemented in the checks.
