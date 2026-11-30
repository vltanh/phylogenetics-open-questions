# Literature and novelty audit

Search date: 29 November 2026 (America/Chicago). This records sources and decisions; a negative search is not a proof of novelty.

## Question and repository exclusion

- **Monod, Lin, Yoshida and Kang**, [Tropical Geometry of Phylogenetic Tree Space: A statistical Perspective](https://doi.org/10.1007/s10013-026-00795-w), Section 6. The [preprint, arXiv:1805.12400](https://arxiv.org/abs/1805.12400), appeared in 2018. Question `monod2026.3` is a broad programme, so the directory remains **Partial**.
- All 286 available PRs were screened in the initial repository audit, alongside 308 fetched remote refs and their history. Prior tropical median, Stiefel, principal-polytope and density-law work was excluded. In particular, [PR 275](https://github.com/vltanh/phylogenetics-open-questions/pull/275) already approaches the distribution questions `monod2026.1/.4`; this directory does not duplicate it. See `REPOSITORY_AUDIT.md` for the complete exclusion list.

## Primary antecedents that are already answered in literature

| Source | Established result and consequence for this work |
| --- | --- |
| Johnson and Kambites, *Idempotent tropical matrices and finite metric spaces*, Adv. Geom. 14 (2014), 253–276, [arXiv:1203.2480](https://arxiv.org/abs/1203.2480), Corollaries 5.7–5.8 | Every finite metric embeds in tropical projective space. Their Hilbert convention is half the oscillation metric used here. The distance-column construction is credited prior work. We add ordered common baselines and coordinate repetition to realize it inside one positive strictly resolved caterpillar topology, optionally with common diameter. |
| J. K. Misiewicz, *Positive definite norm dependent functions on ℓ∞*, Statist. Probab. Lett. 8 (1989), 255–260, [DOI 10.1016/0167-7152(89)90130-2](https://doi.org/10.1016/0167-7152(89)90130-2) | Continuous norm-radial PSD profiles on ℓ∞³ are constant. The generic continuous impossibility is already answered. The fixed-`n ≥ 7` tree statement follows by the explicit six-height realization in this package; it is a consequence of the published theorem, not a new general kernel classification. |
| Schoenberg, *Metric spaces and positive definite functions*, Trans. AMS 44 (1938), 522–536, [DOI 10.1090/S0002-9947-1938-1501980-0](https://doi.org/10.1090/S0002-9947-1938-1501980-0) | CND distances characterize families of exponential PSD kernels. This is cited when interpreting finite powered-distance certificates and the fixed-`n ≥ 7` consequence. It is not postulated as a Lean axiom. |
| Lyons, *Distance covariance in metric spaces*, Ann. Probab. 41 (2013), 3284–3305, [DOI 10.1214/12-AOP803](https://doi.org/10.1214/12-AOP803), [author PDF](https://rdlyons.pages.iu.edu/pdf/dcov-published.pdf) | Negative-type geometry underlies metric probability discrepancies. The signed energy expression in the manuscript follows that framework; the negative rational tree example is checked directly. |
| Ziegel, Ginsbourger and Dümbgen, *Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures*, [arXiv:2206.07588](https://arxiv.org/abs/2206.07588), Theorem 3.1 | Gaussian characteristic kernels are standard. Only the algebraic properties of the centered projective feature map are formal targets here. |
| Yoshida, Barnhill, Miura and Howe, *Tropical Density Estimation of Phylogenetic Trees*, [arXiv:2206.04206](https://arxiv.org/abs/2206.04206) | Tropical KDE uses density profiles. Positivity and normalization of a density do not imply or require a PSD Gram matrix; our obstruction does not refute KDE. |

## Searches and decisions

Primary literature searches combined terms such as `tropical metric negative type phylogenetic`, `tropical radial positive definite kernel`, `ultrametric tree space energy distance`, `finite metric tropical embedding`, `caterpillar tropical distance kernel`, and `positive definite norm dependent l infinity`. We followed cited finite-metric and kernel results to their source papers. The Misiewicz antecedent materially strengthened and narrowed the novelty framing. No matching strict fixed-topology phylogenetic realization or the displayed eight-tree certificate was found.

A timeboxed follow-up sought a classification for the four- and five-height variation norms relevant to fixed five- and six-taxon caterpillars. No verified classification was found. Koldobsky's [arXiv:0903.1433](https://arxiv.org/abs/0903.1433) gives an L0 necessary condition but does not settle these cases: every three-dimensional norm embeds in L0, and its smoothness consequences cannot simply be applied to these polyhedral norms. We therefore say **not settled here**, rather than asserting global openness.

The full four-taxon ultrametric-space obstruction spans topologies. A fixed four-taxon caterpillar has only three distinct heights and its oscillation distance is an L1 pullback; its ordinary Laplace kernel is valid. This distinction prevents an incorrect strengthening of the small-taxon result.

## Claimed contribution and remaining scope

The claimed new part is the explicit realization inside positive fully resolved fixed tree topologies, its geometric transfer to established kernel theory, the exact finite phylogenetic certificates including binary common-height extensions, and the self-contained all-taxa constant-plus-nugget characterization. No ambient embedding, general continuous radial theorem, Gaussian theorem, or density law is claimed as new. The broad statistical question, fixed `n = 4,5,6` full-space continuous classification, and general discontinuous fixed-`n` classification are not resolved by this package.
