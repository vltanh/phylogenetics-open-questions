# Selection and literature audit

Audit date: November 29, 2026. Base repository commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Original question

`moulton2004.1`: study further the connection between the edge-product space and tree-indexed Markov processes. The source is Moulton and Steel, *Peeling phylogenetic “oranges”*, Advances in Applied Mathematics 33 (2004), 710–727, DOI [10.1016/j.aam.2004.03.003](https://doi.org/10.1016/j.aam.2004.03.003). Its Introduction (p. 711) already states the quotient connection for a fixed stationary reversible rate matrix and proposes further study.

Primary full text inspected: [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/oranges.pdf). The proposed result is an explicit formula inside an important subfamily, not a first existence or identifiability claim.

## Repository exclusions

Inspected `questions.tsv`, `drafts.tsv`, current root directories, all remote branch paths and all-state pull-request searches. The current main table does not list the off-main work below, so the PR/branch audit was necessary.

| Question | Existing approach | Decision |
| --- | --- | --- |
| `moulton2004.2` | [PR 18](https://github.com/vltanh/phylogenetics-open-questions/pull/18): forced-merger common lower bounds | Excluded |
| `moulton2004.3` | [PR 33](https://github.com/vltanh/phylogenetics-open-questions/pull/33): upper constraints and common-partition joins | Excluded |
| `moulton2004.4` | Regularity and topology answered in published work | Excluded |
| `lueg2024.3`, `.4`, `.5` | Existing main-tree packages | Excluded |
| `lueg2024.7` | [PR 85](https://github.com/vltanh/phylogenetics-open-questions/pull/85): bounded three-taxon curvature | Excluded |
| `moulton2004.1` | No prior question directory or approach found in the inspected branch/PR records | Selected |

Relevant all-state searches included `moulton2004 OR kim2000 OR garba2021 OR lueg2024` and `Tuffley OR "lower bound" OR oranges`. An exact quoted-ID GitHub search failed to return PR 18 even though the broader text search found its directory link, so negative exact-ID searches were not treated as sufficient evidence.

## Results already in the literature

1. **Group-based Fourier edge products.** Sturmfels and Sullivant, *Toric ideals of phylogenetic invariants*, [arXiv:q-bio/0402015](https://arxiv.org/abs/q-bio/0402015), Section 2 and the worked quartet parametrization (4). The paper explicitly credits Evans–Speed and Székely–Steel–Erdős. The statement that a Fourier coordinate is the product of edge transforms indexed by descendant group sums is background. Both March and May 2005 publisher versions appear in bibliographic databases; the draft cites the March DOI [10.1089/cmb.2005.12.204](https://doi.org/10.1089/cmb.2005.12.204).
2. **Binary matching reconstruction.** Bresler and Karzand, *Learning a tree-structured Ising model in order to make predictions*, Annals of Statistics 48 (2020), 713–737, [DOI 10.1214/19-AOS1808](https://doi.org/10.1214/19-AOS1808), with [supplement](https://doi.org/10.1214/19-AOS1808SUPP). The [author arXiv version](https://arxiv.org/pdf/1604.06749) includes the higher-order-marginal argument in Appendix H. This route was initially derived during this task and then rejected as a novelty claim after the literature search.
3. **Binary higher moments and matching algorithm.** Nikolakakis, Kalogerias and Sarwate, *Predictive learning on hidden tree-structured Ising models*, JMLR 22(59):1–82 (2021), [official page](https://www.jmlr.org/papers/v22/19-149.html), [PDF](https://www.jmlr.org/papers/volume22/19-149/19-149.pdf), Theorem 10, Section 3.3 and Algorithm 2. It explicitly cites the related matching expression of Bresler–Karzand. Binary moments are not a new result of this package.

## Targeted novelty searches

Both available web search engines were used, with stronger-coverage checks for:

- `"phylogenetic" "Fourier" "perfect matching"`
- `"tree" "Ising" "pairwise correlations" "higher order"`
- `"edge-product" "Lipschitz"`
- `"phylogenetic" "zero-sum" "partition"`
- `"group-based" "pairwise" "moments" tree`
- `"Jukes Cantor" "Fourier" "pairwise correlations"`
- `"group-based" "cycle cover"`
- `"Fourier" "tree" "zero-sum" reconstruction`
- `"Jukes-Cantor" "travelling salesman"`
- `"phylogenetic" "balanced" "cycle" "correlation"`

The first group found the exact binary precedent. The later searches found the classical group-based parametrization and unrelated phylogenetic/TSP or cycle-cover work, but no arbitrary-group balanced-cycle formula. Search absence cannot certify novelty; specialist comparison with alternative formulations remains needed.

## Scope retained

The coefficient formula uses one common nontrivial edge eigenvalue `r_e` for every nonzero group character. It does not apply unchanged to Kimura models with distinct eigenvalues, even though those models are also group-based. Standard model identifiability and tree reconstruction are not claimed as new. The subset dynamic program is an explicit exact implementation, not a novel general DP method or a faster worst-case reconstruction algorithm.
