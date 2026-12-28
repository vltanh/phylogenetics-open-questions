# Prior-work audit for `pradhan2018.2`

Audit date: 2026-11-29. Decision: **untouched repository target; Partial algorithmic
advance, with substantial published results explicitly credited**.

## Repository search

The baseline checkout was `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
Before this directory was introduced, all tracked files and the titles and full
bodies of all 285 existing PRs in the retrieved snapshot were searched for
`pradhan2018.2`, `Pradhan`, `phylogeny mixture`, `PPM`, and `El-Kebir`.
No matching earlier PR was found. Outside the catalogue/paper index, the tracked
repository search found no previous treatment. This records the retrieved
snapshot, not a guarantee about unseen private work or later PRs.

The exact catalogue request is to develop algorithms that sample PPM solutions
near-uniformly with reasonable running time on practical instance sizes because
the uniform rejection sampler does not scale. The catalogue locates it in
Pradhan–El-Kebir 2018, §5 p. 291, with §4.3 p. 290 as context.

## Primary sources checked

| Source | What is already established | Consequence for this package |
| --- | --- | --- |
| Pradhan and El-Kebir, *On the Non-uniqueness of Solutions to the Perfect Phylogeny Mixture Problem*, RECOMB-CG 2018, [DOI](https://doi.org/10.1007/978-3-030-00834-5_16), [author PDF](https://www.el-kebir.net/public/preprints/RECOMBCG18_Pradhan_El-Kebir.pdf) | Original sampling question and rejection method. | The target is practical sampling, not mere existence of an exponential enumeration algorithm. |
| Qi, Pradhan, and El-Kebir, *Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors*, 2019, [full article](https://link.springer.com/article/10.1186/s13015-019-0155-6) | #P-completeness, constant-factor approximation hardness, no FPAUS unless RP=NP, exactly uniform rejection; Proposition 1 and Theorem 2 give the tree/mixture correspondence; Fact 6 identifies distinct profiles with DAG ancestry. | These parts are answered in literature and are not claimed as new. The fixed observed-root, distinct-profile scope follows the original model. |
| El-Kebir, Oesper, Acheson-Field, and Raphael, *Reconstruction of clonal trees and tumor composition from multi-sample sequencing data*, 2015, [article](https://doi.org/10.1093/bioinformatics/btv261) | Constrained ancestry-arborescence characterization, exact reconstruction, and collapse of identical frequency columns. | The model bridge and collapse observation are prior work. Reconstruction collapse alone does not preserve the full labelled count or uniform law. |
| Björklund, Husfeldt, Kaski, and Koivisto, *Fourier meets Möbius: fast subset convolution*, STOC 2007, [author preprint](https://arxiv.org/abs/cs/0611101) | Ranked zeta/Möbius transforms evaluate subset convolution in single-exponential time. | The transform and its speedup are prior art. The manuscript proves its specific full-coefficient application and PPM factorization. |
| Jukka Kohonen and Jukka Corander, *Computing Exact Clustering Posteriors with Subset Convolution*, [author preprint](https://arxiv.org/abs/1310.1034) | Exact partition posterior statistics using subset convolution. | Exact partition uncertainty calculations have precedent outside PPM. |
| Ray, Jia, Safavi, van Opijnen, Isberg, Rosch, and Bento, *Exact inference under the perfect phylogeny model*, [author preprint](https://arxiv.org/abs/1908.08623), §3.4 | EXACT scans all rooted trees or all spanning trees of a supplied DAG, computes exact noisy-data fit, and supports exact statistics. | Exact PPM inference is already available on small instances. The present algorithm improves the worst-case counting representation for the noiseless DAG model; no universal empirical superiority is claimed. |
| Marangola, Sheikholeslami, and Bento, *Constraints on the perfect phylogeny mixture model and their effect on reducing degeneracy*, [author preprint](https://arxiv.org/html/2512.24930v2), [2026 article](https://doi.org/10.1109/TCBBIO.2026.3726506) | Ensemble analyses of degeneracy and of longitudinal/alternative restrictions. | Extra PPM constraints are an existing direction. The present theorem covers arbitrary local child-set predicates, not every global constraint considered there. |
| Qi, Schmidt, and El-Kebir, *Inferring and summarizing tumor phylogenies from bulk DNA data*, 2026, [full article](https://link.springer.com/article/10.1186/s13015-025-00295-5) | Sapling infers high-likelihood trees and compact backbone summaries of plausible solution spaces. | This is relevant recent sampling/uncertainty work, but does not give the exact subset-counting sampler developed here. |
| Mező, Ramírez, and Wang, *On generalized derangements and some orthogonal polynomials*, Integers 19 (2019), A6, §5.2, [journal PDF](https://math.colgate.edu/~integers/t6/t6.pdf) | Classical Lah numbers count partitions into nonempty ordered lists, with formula `b!/ℓ! × binom(b−1,ℓ−1)`. | The enumerative formula is credited as classical. The PPM structural bijection, rather than Lah enumeration itself, is the contribution. |
| Gilmore, *Trees, forests, and total positivity: I. q-trees and q-forests matrices*, EJC 28(3) (2021), P3.54, §3.1, [DOI](https://doi.org/10.37236/10465) | Classical specified-root forest enumeration and a Prüfer coding, equation (3.21). | The zero-graft forest count and coding are standard combinatorics, explicitly outside the new Lean targets. |

The October 2026 revision of Marangola et al. explicitly uses brute-force tree
enumeration for small instances in Appendix A. Both that revision and the
February 2026 Sapling paper were included in the final refresh.

## Search strategy and novelty limit

Searches combined the original authors/title with `uniform`, `exact sampling`,
`subset convolution`, `counting`, `perfect phylogeny mixture`, `PPM`, and
`tumor phylogeny`. Both search engines were used, and relevant primary papers
were opened, including recent 2025–2026 constraint work. Searches also checked
EXACT and related exact reconstruction methods rather than treating the original
2018 paper as the end of the literature.

No retrieved source supplied this specific local-child partition transform for
exact uniform PPM sampling, with the stated `O(n³ 2ⁿ)` count and conditional
sampling bounds. That is a bounded negative search result, not a proof of
priority. The paper therefore presents a **Partial** advance and credits the
general techniques. It does not claim that uniform sampling or exact PPM
inference was previously unavailable.

The structural continuation searched combinations of `perfect phylogeny mixture`
with `identical profiles`, `equal frequency`, `repeated columns`, `Lah`,
`generating function`, `exact counting`, and `uniform sampling`. The original
2015 collapse statement and 2019 two-sample hardness were rechecked; two samples
do not imply only two distinct frequency profiles. No retrieved PPM source gave
the specific top-chain/bounded-lower-bundle characterization or its labelled
uniform sampler. This remains a bounded novelty search, not a priority guarantee.
The three-tree instance `(1, 1/2, 1/2)` establishes why simply collapsing duplicate
columns and expanding one chain does not finish the sampling problem.

## Selection rationale

The original question has stood since 2018. It is a suitable target because the
ancestry-DAG formulation already isolates local child capacities, which can be
combined without enumerating all parent assignments. The result supplies a
working exact algorithm, marginal probabilities, and a sharp factorial
rejection example. The extension to equal-profile ancestry cycles is included by an independently
reviewed root-component bijection and exact deconvolution. The continuation in
the same question directory settles a broad polynomial class: at most two
distinct nonzero profiles, arbitrarily many labels and zeros, any number of
samples, and a specified observed root, under the original sum conditions.
General practical scaling,
noisy data, and global side constraints remain follow-up work.
