# Source and novelty audit

Review date: **29 November 2026** (client date). This is a bounded primary-source audit, not a claim that every publication has been searched.

## Selected question

`questions.tsv`, row ID `feragen2013.2`, family **Principal component analysis and dimensionality reduction**:

- Feragen et al. (2013), *Tree-Space Statistics and Approximations for Large-Scale Analysis of Anatomical Trees*.
- [Original DOI](https://doi.org/10.1007/978-3-642-38868-2_7).
- Location: Section 3.2, equation (2), page 79.
- Target: minimize squared projection distances over both endpoints of a geodesic segment.

The coordinating agent refreshed repository PR metadata through **#213** and found no prior attempt tagged `feragen2013.2`. This complements the branch/directory exclusion audit; the initial shared baseline was `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Prior `nye2017.2`, `nye2017.7`, `page2020.1`, `lin2017.1/.2/.3`, the completed `kupczok2008.2`, and the user's separate tropical workflow were excluded. The current package changes only this question's new directory.

## Primary sources actually checked

| Source | Relevant material | Boundary for the present contribution |
|---|---|---|
| [Feragen et al., author-uploaded original paper](https://www.researchgate.net/publication/261253166_Tree-Space_Statistics_and_Approximations_for_Large-Scale_Analysis_of_Anatomical_Trees) | The page attributes the full text to Aasa Feragen. Section 3.2 defines unrestricted endpoint optimization, states the computational problem as open, and gives a sampled-endpoint approximation. | We solve the full endpoint objective in the two-dimensional book model, not merely a finite sample-endpoint restriction. |
| [Nye 2014, author arXiv submission](https://arxiv.org/abs/1409.0761) | Stochastic unrestricted-endpoint search; the abstract explicitly permits local convergence. DOI: [10.1109/TCBB.2014.2309599](https://doi.org/10.1109/TCBB.2014.2309599). | A stochastic search is prior; a complete global finite candidate search is the intended distinction. |
| [Feragen–Nye, author chapter preprint](https://www2.compute.dtu.dk/~afhar/papers/strat_stat.pdf) | Examples 1.1–1.2 define spiders/books. Sections 1.2.1–1.2.2 give open-book PC1 stickiness and mean/component examples; §1.3.2 reviews endpoint algorithms. Published as *Statistics on Stratified Spaces* (2020), preprint dated 14 March 2019. | Open-book PCA examples and stickiness are prior. We found no arbitrary-sample exact book algorithm in this source. |
| [Sommer–Lauze–Nielsen, author preprint](https://arxiv.org/abs/1008.1902) | Optimization over geodesics for principal geodesic analysis on manifolds. | Its geometry/optimization setting does not supply the present nonsmooth book candidate construction. |
| [SymPy 1.14 polynomial reference](https://docs.sympy.org/latest/modules/polys/reference.html) | Exact real roots, rational isolation, resultants and root representations. | Standard arithmetic/software infrastructure; no novelty claimed for root isolation. |

Searches included the original title and combinations of “principal geodesic”, “open book”, “principal component”, “exact”, “least squares”, and “polynomial algorithm”, using both search engines. The inspected primary sources did not reveal the present arbitrary-page, arbitrary-sample global algebraic construction. This does not establish absolute bibliographic novelty.

## Existence-source caution resolved in the proof

Feragen et al.'s Proposition 3 states existence and nonuniqueness, and its proof restricts endpoints to the smallest origin-centered ball containing the data. We do **not** use that endpoint bound. The manuscript instead proves a complete normalized-frame compactness argument with explicit offset and projection-parameter bounds. A failed download from the Copenhagen file endpoint was an HTML access challenge, not a paper PDF; it was not used as source evidence. The author-uploaded full text above was used to inspect the original statement.

## Precise advance and remaining problem

The result covers the complete finite class `R × Spider_k`, `k ≥ 2`, for arbitrary finite nonnegative weighted samples, including all degeneracies treated in the paper. The new mechanism is exact metric projection, finite intercept elimination, degree-at-most-six stationary equations, and global finite candidate coverage with finite endpoint recovery. The raw metric and the global coverage proof are explicit in Lean.

An isometrically identified chart can use the result when the recovered segment is contained in that chart. We do not prove that the global BHV PC1 lies in a supported book, nor solve higher-dimensional book PCA or general BHV/anatomical-tree PCA. The original catalogue question therefore remains open in general.

## Formal and implementation boundaries

The formal candidate family uses all regimes, while the default implementation enumerates closures of full-dimensional arrangement cells. The paper supplies the finite-line closure argument, and the checker compares this pruning to exhaustive regimes on generic and degenerate fixtures. `--exhaustive-regimes` exposes the formal reference family directly. Root isolation, the rational parser, interval/resultant routines, and the pruning implementation are outside kernel formalization. The degree-six field-output observation is an elementary arithmetic consequence of the candidate formulas; a number-field backend is not formalized.
