# Selection and source audit

Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`, `questions.tsv`, entry `mckenzie2000.1`.

**Priority:** a 2000 theoretical question with an implementable exact algorithm and a clearly stated statistical guarantee. The current open-PR inventory was checked before selection; no existing PR for this question was found. The result is partial because reconstruction-error calibration remains external.

## Primary sources consulted

1. **McKenzie and Steel (2000)**, *Distributions of cherries for two models of trees*, Mathematical Biosciences 164, 81–92. [DOI](https://doi.org/10.1016/S0025-5564(99)00060-7). [University-hosted 1999 preprint](https://ir.canterbury.ac.nz/server/api/core/bitstreams/246ff6f4-967f-4550-9f98-c4b3d671fe84/content). The published abstract and the preprint establish the cherry tests and rooted/unrooted conventions. The catalogue places its reconstruction-uncertainty question in the published Section 5; that exact sentence is absent from the accessible May 1999 preprint, so the catalogue's wording is not presented as a verified direct quotation.
2. **Robinson and Foulds (1981)**, *Comparison of phylogenetic trees*, Mathematical Biosciences 53, 131–147. [DOI](https://doi.org/10.1016/0025-5564(81)90043-2). Used for the standard contraction/distance interpretation. The specific rooted convention is explicitly defined in the manuscript; it is not confused with unrooted bipartitions.
3. **Semple and Steel (2003)**, *Phylogenetics*, Chapter 3. Standard background on rooted trees and compatible hierarchies. Steel's [author-hosted introductory lectures](https://www.math.canterbury.ac.nz/~m.steel/files/presentations/winthrop1_to_4.pdf), slides 33–36, explicitly give the hierarchy/tree bijection and cluster-inclusion refinement order. This background is not claimed as a new theorem or formalized in this package.
4. **Choi, Thompson, and Wu (2020)**, *On cherry and pitchfork distributions of random rooted and unrooted phylogenetic trees*. [arXiv:2002.12643](https://arxiv.org/abs/2002.12643). Supports treating rooted Yule/PDA laws as established background, not a new result.
5. **Berger and Boos (1994)**, *P Values Maximized Over a Confidence Set for the Nuisance Parameter*, JASA 89, 1012–1016. [DOI](https://doi.org/10.1080/01621459.1994.10476836). Prior confidence-set maximization principle; the union-bound correction is credited accordingly.

## Novelty boundary

Searches combined cherry counts/distributions with Robinson–Foulds, uncertainty, radius/balls, and dynamic programming. Existing RF-distribution algorithms and classical cherry laws are relevant neighboring work. No identical cherry-attainability DP was found in this targeted search. This is not an exhaustive literature review or a claim that novelty has been certified.

The intended contribution is the exact attainable cherry set within a bounded rooted error model, actual witnesses, and its conservative testing implementation. The local pairing construction is elementary. The statistical union bound is classical. Neither is presented as an independently novel general principle.

## Deferred older alternatives

- `yule1925.2` and `.3`: binomial thinning of genus-size laws and subsequent evolution. The original paper's finite-time model is more than the stationary Yule–Simon distribution. Reed and Hughes (2007), *Theoretical size distribution of fossil taxa: analysis of a null model*, [DOI](https://doi.org/10.1186/1742-4682-4-12), already develops substantial catastrophe/pioneering-genus extensions. A generic PGF-thinning identity would not by itself settle the original fit/evolution question.
- `ewens1972.1`: exact entropy-statistic distribution. Existing conditional enumeration tests already cover much of the computational direction; a direct pushforward formula would risk restating known work without a useful improvement.
- `aldous1996.2`: group-elimination classification. Potentially high impact, but no sufficiently short new route was identified in this pass.

## Reproducibility boundary

Exact Python enumeration was executed. The Lean proofs were inspected as source, and standalone definitions/signatures were synchronized. Compilation, kernel checking, axiom audit execution, Comparator, NanoDa, and any remote Palomar submission were not performed.
