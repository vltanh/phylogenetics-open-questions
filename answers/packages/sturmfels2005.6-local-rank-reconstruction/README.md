# Topology recovery from local flattening invariants

In Section 8, p. 227, Sturmfels and Sullivant ask how invariant-based phylogeny recovery can be made practical when the candidate trees, variables and polynomials are exponentially numerous. Their next sentences propose using rank conditions for local features and assembling a tree from them. [Sturmfels and Sullivant, Section 8](https://doi.org/10.1089/cmb.2005.12.204)

Eriksson's algorithm greedily joins leaf blocks using at most `(n−1)²−3` sparse flattening SVDs for `n≥4`. Those full-data flattenings can still have exponentially large ambient dimensions. The quartet version keeps the individual tests small as well. [Eriksson, Algorithm 19.12 and Proposition 19.13](https://doi.org/10.1017/CBO9780511610684.023)

## Rank test and assembly

For each four-taxon set, count the 256 DNA patterns directly in the alignment. Each candidate split puts the same counts in a `16×16` matrix, indexed by the states of the two pairs. The displayed split has rank 4 and each alternative rank 16 at population frequencies. The minimum vertex separator has size one for the displayed split and two for each other split. The theorem applies directly to marginal distributions on subsets of leaves. Its hypotheses require invertible transitions, positive root probabilities and strictly positive internal transition entries. They hold in the usual positive-length Jukes–Cantor and irreducible Kimura settings with finite lengths and positive root frequencies. Zero-length internal edges can remove the rank gap. [Snyman, Fox and Bryant, Theorem 8 with (C1)–(C3)](https://doi.org/10.1007/s00285-023-01875-y)

The rank-4 condition is the simultaneous vanishing of the `5×5` minors. The square root of the sum of the squared fifth through sixteenth singular values is the Frobenius distance to rank at most 4, so one decomposition gives a score for the whole family. This also addresses the original group-based setting. For a Kimura 3-parameter quartet, Casanellas and Fernández-Sánchez identify the equivalent rank-one tests on the four Fourier blocks on the open set in their equation (8). Their Theorem 5.3 and Remark 5.7 give the corresponding connection for equivariant models under the stated marginal rank conditions. [Casanellas and Fernández-Sánchez, Lemma 3.2, Theorem 5.3 and Remark 5.7](https://doi.org/10.1137/24M1644821)

Complete compatible quartets determine the unrooted binary tree. It even suffices to fix a leaf `r` and use only the quartets containing it. Replace a split `ab|cr` by the rooted triple `ab|c`, run the Bryant–Steel OneTree algorithm, then reattach `r` at the root and forget the root. In this application the triples are the complete rooted triple set of a binary tree, so they determine that tree. [Bryant and Steel, OneTree and Propositions 2 and 13](https://doi.org/10.1006/aama.1995.1020)

The common-leaf restriction uses `binom(n−1,3)` four-taxon counts and three constant-size decompositions per set. For an alignment of `L` sites, a direct pass through the sites per set takes `O(L n³)` operations at fixed alphabet size, and OneTree takes `O(n⁴)` by its published bound. For fixed `n` and independent sites from the stated model, empirical frequencies converge and the strictly separated population scores yield the correct compatible quartets with probability tending to one. This pointwise consistency supplies no uniform finite-alignment guarantee.

## Published finite-data use

Fernández-Sánchez and Casanellas introduced Erik+2, which evaluates the row- and column-normalized flattenings for each quartet split by their singular-value tail distances. They tested the three-way scores under several substitution and mixture settings, including the four-taxon subalignments of an eight-species yeast dataset. [Fernández-Sánchez and Casanellas, Methods, equations (1)–(2) and Table 2](https://doi.org/10.1093/sysbio/syv086)

Casanellas and colleagues evaluated Erik+2 weights with full-tree assembly on simulations with 495 quartets per 12-taxon tree. They report recovery and timings for the tested finite alignments and link to the assembly code. Their methods accommodate conflicting empirical quartet scores. The simple exact assembly guarantee above applies to compatible calls. [Casanellas et al., Sections 1.2, 2.1 and 2.4 and Appendix A.1](https://doi.org/10.1007/s11538-023-01167-y)

Statistical goodness-of-fit is covered by a separate question. [`sturmfels2005.5`](../../../questions/sturmfels2005.5.json)

Bernd Sturmfels and Seth Sullivant posed the question. The cited authors developed the algorithms, rank theorems and evaluations. The-Anh Vu-Le directed the catalogue work with OpenAI Codex assistance.
