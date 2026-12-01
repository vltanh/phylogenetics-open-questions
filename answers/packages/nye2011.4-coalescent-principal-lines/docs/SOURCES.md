# Primary sources and prior-work audit

Audit date: **29 November 2026**, using the session calendar. This records a targeted literature and repository search; absence from these searches is not an exhaustive novelty guarantee.

## Catalogue question and repository history

`nye2011.4` asks for distributions arising from population-genetic effects on gene phylogenies and sampling theory for principal lines. Its source is Nye's conclusion, Section 6, printed p. 2737. The precise catalogue row is in [QUESTION.tsv](QUESTION.tsv).

The coordinating audit started from repository main `0960bcc`, checked all 308 fetched remote-reference trees, and searched pull requests in all states. The exact question search found no earlier `nye2011.4` package or PR. Broader coalescent/principal-line and sampling searches were also considered. The audit record is [SELECTION.md](SELECTION.md).

Related repository work is credited rather than presented as new:

- [PR #373](https://github.com/vltanh/phylogenetics-open-questions/pull/373), on `nye2017.5`, provides deterministic spider optimization. Its top-two radial-score reduction is background here; the present question concerns the sampling distribution and the original random anchor.
- Existing work associated with Takazawa–Sei and PR #427 concerns density estimation and bending. The MSC density used here is already in the literature.

This package addresses one new catalogue question and does not change those prior packages.

## Primary literature and exact roles

### Nye (2011): original objective and anchor

T. M. W. Nye, *Principal components analysis in the space of phylogenetic trees*, Annals of Statistics 39, 2716–2739. [DOI](https://doi.org/10.1214/11-AOS915); [full electronic reprint](https://arxiv.org/pdf/1202.5132).

Sections 2.1–2.4 define entire geodesic lines, the two distinct objectives, projection, the consensus center, and admissible simple lines. Section 2.2, electronic pp. 10–11, uses a strict frequency threshold above one half and averages a retained edge's length over the observations containing that edge. Section 2.3 measures parallel squared distances from that selected center. These conventions were checked directly: replacing them by unconditional mean lengths or by centered projected variance would change the counterexample. Section 1.2 supplies the pendant/internal product decomposition. The root marker makes the three rooted topologies valid quartet split choices.

### Takazawa–Sei (2024): the density is already known

Y. Takazawa and T. Sei, *Maximum likelihood estimation of log-concave densities on tree space*, Statistics and Computing 34, article 84. [Full primary article](https://link.springer.com/article/10.1007/s11222-024-10400-0).

Section 2.1 states the root-leaf convention and describes the three-ray space. Appendix B, especially equations B9–B14, derives the MSC internal-edge densities used in this package. The density is therefore not claimed as a new result. Its moment expansion is included to make the subsequent score and covariance calculations reproducible.

### Degnan et al. (2009): the consensus threshold is already known

J. H. Degnan, M. DeGiorgio, D. Bryant, and N. A. Rosenberg, *Properties of consensus methods for inferring species trees from gene trees*, Systematic Biology 58, 35–54. [DOI](https://doi.org/10.1093/sysbio/syp008); [full primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC2909780/).

The “Majority-Rule Consensus — Three taxa” subsection gives the concordance probability $1-2e^{-T}/3$ and threshold $T>\log(4/3)$. We credit that threshold explicitly. The proposed result here is its propagation through Nye's conditional-length anchor and optimized parallel-score statistic, including the two-atom and local-alternative limits.

### Benner–Bačák–Bourguignon (2014): consensus-length concerns

P. Benner, M. Bačák, and P.-Y. Bourguignon, *Point estimates in phylogenetic reconstructions*, Bioinformatics 30, i534–i540. [DOI](https://doi.org/10.1093/bioinformatics/btu461); [full primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC4147914/).

The discussion explains how averaging lengths only over retained-edge occurrences discards information and can distort the geometric summary. The present work does not claim to discover those general shortcomings. It calculates their specific effect on an optimized PCA score under an explicit population-genetic law.

### Fang–Santos (2019): nonsmooth bootstrap theory

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Review of Economic Studies 86, 377–412. [Published article](https://academic.oup.com/restud/article/86/1/377/5094886); [author preprint](https://arxiv.org/abs/1404.3763).

Sections 2–3 develop directional limit theory and explain why ordinary bootstrap inference can fail for nonsmooth transformations of Gaussian limits. Our shifted-fold expression and ordinary-bootstrap failure are applications of this established mechanism. The contribution claimed here is the explicit MSC calculation, line-selection probability law, and symmetry-based repair with its stated parameter restrictions.

### Bickel–Freedman (1981): empirical bootstrap foundation

P. J. Bickel and D. A. Freedman, *Some asymptotic theory for the bootstrap*, Annals of Statistics 9, 1196–1217. [DOI](https://doi.org/10.1214/aos/1176345637); [primary-paper PDF mirror](https://www.math.ntu.edu.tw/~hchen/teaching/LargeSample/references/BickelFreedman81.pdf).

Section 2 establishes bootstrap limits for sample means, including multivariate data. We use classical finite-moment empirical bootstrap reasoning for the count, first-moment, and second-moment vector. The scalar iid CLT, Cramér–Wold device, continuous mapping, strong laws, and symmetric-random-walk recurrence are also standard background, not proposed contributions.

### Aliatimis et al. (2026): recent adjacent MSC covariance work

G. Aliatimis, R. Yoshida, B. Boyacı, and J. A. Grant, *Covariance decomposition for distance based species tree estimation*, BMC Bioinformatics 27, article 228, published 4 July 2026. [DOI](https://doi.org/10.1186/s12859-026-06495-z); [PMC article](https://pmc.ncbi.nlm.nih.gov/articles/PMC13625400/); [PubMed record](https://pubmed.ncbi.nlm.nih.gov/42401792/).

This recent paper derives covariance information for distance-based species-tree estimators under MSC and substitution noise, including GLASS, STEAC, and METAL, and uses Gaussian sampling for METAL split support. It is relevant adjacent sampling work. The inspected material did not supply the consensus-anchored principal-line score law studied here. Direct PMC retrieval encountered a browser-check wall; this assessment used indexed primary text and the PubMed abstract, with the publication details also checked against the authors' institutional record.

## Search coverage and conclusion

Both available search engines were used across the coordinated audit. Queries included `coalescent principal geodesic asymptotic`, `coalescent principal lines`, `tree space principal sampling distribution`, `Takazawa Sei coalescent moment`, `phylogenetic principal folded normal`, `Nye coalescent variance consensus`, and combinations of `phylogenetic`, `principal`, `consensus`, and `inconsistent`. Follow-up searches checked the 2026 covariance paper and the original bootstrap literature.

The audit found established answers for the density, consensus threshold, deterministic small-space optimization, and generic nonsmooth-bootstrap mechanism. It did not find an earlier treatment supplying the explicit principal-line sampling laws, the propagated two-atom score limit at the native consensus transition, or the particular symmetry-preserving repair developed here. These are the proposed model-specific contributions; priority remains subject to further expert review.

The paper handles all fixed $T\ge0$ in the stated rooted three-taxon model, including the star case. It does not resolve general-taxon sampling theory, linked loci, reconstruction error, unequal population scales, or uniform adaptive inference near transition regions. The result is **Partial** for the broader catalogue question. Formalization limits are separately recorded in [FORMAL_SCOPE.md](FORMAL_SCOPE.md); no external submission or kernel verification is claimed.
