# Literature and scope audit

## Question and answer status

Catalogue question `stefankovic2007-pitfalls.4` asks whether nonidentifiable mixture distributions occur under Tamura–Nei or HKY. The original question is in Štefankovič and Vigoda, *Pitfalls of Heterogeneous Processes for Phylogenetic Reconstruction*, Systematic Biology 56(1), 113–124 (2007), p. 119. [DOI](https://doi.org/10.1080/10635150701245388) · [author PDF, including supplement](https://www.cs.rochester.edu/~stefanko/Publications-new/J11.pdf).

**Claimed — literature-derived resolution in the authors' fixed-stationary-distribution framework.** Positive finite-length TN93 mixtures on one binary topology have a recoverable common topology; HKY inherits the conclusion as a submodel. The operative linear topology invariants were already published by Casanellas, Homs and Torres (2024). This package gives the positive-parameter implication, explicit tests, and a matching source-reviewed Lean draft. It does **not** claim to discover a new invariant.

## Why common stationary frequencies are the intended domain

The technical companion makes the scope explicit:

Štefankovič and Vigoda, *Phylogeny of Mixture Models: Robustness of Maximum Likelihood and Non-Identifiable Distributions*, Journal of Computational Biology 14(2), 156–189 (2007). [DOI](https://doi.org/10.1089/cmb.2006.0126) · [author PDF](https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf).

- Section 1.1, pp. 157–158, fixes a distribution `π`; the root has law `π`, and every edge matrix is reversible with respect to it.
- Definition 1, p. 158, fixes this same `π` for the entire permitted transition-matrix set `M`.
- Section 1.2, pp. 158–159, obtains every component's edge matrices from that one set `M`. Thus components share `π`; they may have different edge matrices, rates, and lengths.
- The default is the unrestricted edgewise framework. A single common rate matrix is an additional restriction, not a condition needed for the answer here.
- The open positive, finite-time setting avoids collapsed internal edges and saturated pendant edges. The original TN93 supplement parameterizes transitions by exponentials.

The original framework therefore does not allow an independent stationary-frequency vector in each component. If two candidate mixtures have different shared vectors, equality of their leaf laws already forces those vectors to agree through the one-leaf marginals. Unknown common `π` is consequently compatible with identifiability; its recovery and the topology contrast are separate steps. Allowing component-dependent `π` is a different question.

## Existing result that supplies the closure

Casanellas, Homs and Torres, *A Novel Algebraic Approach to Time-Reversible Evolutionary Models*, SIAM Journal on Applied Mathematics 84(4), 1845–1867 (2024). [DOI and publisher page](https://doi.org/10.1137/23M1605302) · [authors' computation repository](https://github.com/roserhp/ATR_TN93).

Their Proposition 5.11, p. 1863, identifies four linear topology invariants for the TN93 quartet `12|34`: the transformed coordinates indexed `3434`, `3443`, `4334`, and `4343`. Equation (5.4) evaluates a corresponding coordinate on a crossed topology as a positive frequency factor times `λ₁ − λ₂`. The discussion in Section 6 explicitly assumes the same stationary root and equilibrium distribution.

The present contrast uses the same purine and pyrimidine eigenvector directions, up to nonzero scaling and leaf permutation. For a stochastic continuous-time internal edge, `λ₁ = 1` and the separating eigenvalue lies strictly between zero and one; the pendant eigenvalue factors are positive. This gives a strict sign throughout the positive parameter domain, rather than merely generic nonvanishing. Taking nonnegative mixtures preserves that sign and the corresponding zeros. Subtracting the appropriate two contrast coordinates gives the pairwise separating linear test asked for in the 2007 framework.

This deduction, and its explicit finite-sample/implementation consequences where stated in the paper, are presented as consequences of published invariants. No historical priority claim is made for the elementary positivity or mixture step. The paper and Lean theorem map specify which statements are formalized.

## Earlier and current related literature

1. **Lake (1987).** *A rate-independent technique for analysis of nucleic acid sequences: evolutionary parsimony*, Molecular Biology and Evolution 4(2), 167–191. [DOI](https://doi.org/10.1093/oxfordjournals.molbev.a040433). Linear invariants and their resistance to rate variation are foundational prior work. The 2007 paper already uses Lake's invariants for its JC and K2 results. The strategy of recovering topology from linear contrasts is not new.

2. **Casanellas and Steel (2017).** *Phylogenetic mixtures and linear invariants for equal input models*, Journal of Mathematical Biology 74, 1107–1138. [DOI](https://doi.org/10.1007/s00285-016-1055-8) · [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf) · [preprint](https://arxiv.org/abs/1602.04671). This develops linear invariants and mixture spaces for fixed-stationary-distribution equal-input models, including the F81 submodel. It is an important precursor, but its stated equal-input scope is smaller than unrestricted edgewise TN93.

3. **Casanellas, Garbett, Homs, Korchmaros and Chakrabarty Paul (online 2026; journal volume 2027).** *Computing phylogenetic invariants for time-reversible models: from TN93 to its submodels*. Journal of Symbolic Computation 139, 102610. [DOI](https://doi.org/10.1016/j.jsc.2026.102610) · [publisher](https://www.sciencedirect.com/science/article/pii/S0747717126000581) · [arXiv:2505.20526](https://arxiv.org/abs/2505.20526). The abstract and preprint describe mixture spaces and invariants for F81 and F84 and their relationship to TN93. This is current adjacent work, not the source needed for the TN93 topology-test proof.

4. **Bandelt and Dress (1986).** *Reconstructing the shape of a tree from observed dissimilarity data*, Advances in Applied Mathematics 7(3), 309–343. [DOI](https://doi.org/10.1016/0196-8858(86)90038-2) · [publisher](https://www.sciencedirect.com/science/article/pii/0196885886900382). The standard fact that all induced quartet topologies determine a binary phylogenetic tree is credited background. Štefankovič–Vigoda cite this reduction on p. 118. Any extension here from a quartet theorem to a general tree uses that existing reconstruction fact; it is not a newly proved combinatorial theorem.

## Repository overlap audit

The independent screen covered `questions.tsv`, the main-tree snapshot `0960bcc7ac47dc7e28b8be676aaefecac5665507`, **441 open/closed PR records through PR #441**, and the top-level trees of **471 remote branches**, including branches without PRs. The final batch of 42 new or changed branch heads was fetched successfully. Exact searches for the question ID and broader searches for Štefankovič/Vigoda, TN93, Tamura–Nei, HKY and the 2024 DOI found no earlier question-directory attempt on this problem at that snapshot.

Related existing work was distinguished rather than silently ignored:

- [PR #11](https://github.com/vltanh/phylogenetics-open-questions/pull/11): fixed-TN93 pairwise distance and rates-mixture underestimation; it concerns `susko2004.1`, not arbitrary same-topology TN93 mixture identifiability.
- [PR #338](https://github.com/vltanh/phylogenetics-open-questions/pull/338): rates-mixture distance-correction curvature, also a different question.
- [PR #295](https://github.com/vltanh/phylogenetics-open-questions/pull/295): positive Fourier/split parameter recovery for group-based models.
- [PR #317](https://github.com/vltanh/phylogenetics-open-questions/pull/317) and [PR #335](https://github.com/vltanh/phylogenetics-open-questions/pull/335): CFN mixture repulsion/overlap, citing the 2007 work but not addressing TN93/HKY.
- Existing equivariant-mixture work does not establish the fixed unequal-frequency TN93 statement addressed here.

These are finite, dated searches, not a guarantee that no other unpublished or simultaneous work exists. The audit is completed at 2026-11-30 04:33 UTC; the repository was changing rapidly.

## Limits of the result

The claim concerns topology identifiability for mixtures whose components share one positive stationary distribution and one binary tree topology in the positive finite-time TN93/HKY domain. It does not assert identifiability of the number of components, their weights, or their numerical edge parameters. It does not address components with different stationary distributions, heterogeneous tree topologies, unrestricted GTR, or arbitrary boundary degeneracies. Consistency of the explicit contrast estimator does not imply consistency of a misspecified homogeneous maximum-likelihood procedure.

