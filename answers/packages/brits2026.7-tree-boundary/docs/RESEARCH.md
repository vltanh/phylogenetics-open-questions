# Source conventions and scope

[Brits, Holtgrefe, van Iersel and Martin, version 3](https://arxiv.org/abs/2607.12919v3) give the tree monomial and network mixture in Section 2.2, equations (3) and (4). Page 8 specifies real stochastic matrices, positive definiteness, the open interval on nontrivial eigenvalues and the equality between C and T in K2P. The endpoint question in Section 6, p. 25 concerns replacing that eigenvalue interval by `(0,1]`. Corollary 4.10 concerns closed inheritance weights with strict transition eigenvalues. The present comparison works at either choice of inheritance convention and tests the loss of strict-transition explanations separately.

A unit eigenvalue at just one nonzero character is possible under Kimura. Positive definiteness plus exclusion of the identity matrix alone would allow this degeneracy. The strict comparison uses the source's explicit open interval for each nonzero character. The boundary domain includes the partial degeneracy, with nonnegative transition entries. A separate law imposes the continuous-time product inequalities. The paper uses a fixed orientation of every triangle in setting up the switch table.

## Relation to the literature

[Bryant, Section 3.4](https://arxiv.org/abs/0806.1378) relates Hadamard conjugation to inversion on trees. Applied to a network core, the log transform can have nonzero coefficients at labelings outside every single split. An edge channel only moves the coefficients at its own side. The intersection test retains all the other coefficients, then imposes the stochastic and model constraints on the ratios of the recovered spectra.

[Gross and Long, Example 4.10](https://arxiv.org/pdf/1706.03060) set the Fourier parameters on a cycle edge to one to obtain a contraction, followed by a variety argument. [Sullivant, Example 4.7](https://arxiv.org/html/2507.23056v2) uses identity matrices in graphical contractions. Those constructions explain possible containments. The invisible-split result proves necessity of particular unit channels, including when the common distribution lies outside every single-tree model.

[Currie et al., Theorems 3.1 and 3.2](https://arxiv.org/html/2606.26673v1) describe the JC triangle model and its intersection with another orientation in the positive-length domain. Here the test works on the supplied switching data for a given pair of networks. No uniqueness of the orientation of a triangle is needed.

## Scope of the answer

Fixed-core feasibility requires only the block tables and free sides. Varying over admissible cores and the independent rescalings parametrizes all common signals. To exclude the old image at a point one must rule out any strict explanation on at least one side. A strict test at the supplied parameters alone would miss alternative explanations. The general formulas allow quantifier elimination over real closed fields after replacing the log transform by integer powers and introducing positive roots. They give an effective description with no claim of efficient elimination.

For level-one networks, active cycles are tested using sparse assignments of characters at the ports. The connector spectra are formal positive quantities until multiplication on the resulting tree splits. The examples include an inadmissible intermediate connector whose product on a bridge is admissible, a Kimura signal outside the displayed tree images and an intersection containing a non-tree JC signal. The analysis is at the level of exact population distributions.
