# Source and novelty audit

Research date: **29 November 2026**. This is a bounded primary-source audit, not an exhaustive priority search. The coordinating agent refreshed repository PR metadata through #213 and found no previous attempt for `willis2019.3`. The catalogue row is preserved verbatim in `question.json`; the catalogue itself is unchanged.

## Original question

Amy Willis, *Confidence sets for phylogenetic trees*, JASA 114 (2019), 235–244, §7.2 (published p.242):

- DOI: https://doi.org/10.1080/01621459.2017.1395342
- Author version: https://arxiv.org/abs/1607.08288 and https://arxiv.org/pdf/1607.08288
- The author version dated 13 October 2017 places §7.2 at PDF p.25. The section proposes incorporating differing uncertainty in estimated input trees into confidence-set construction through meta-analysis.

The catalogue describes this as further theoretical work, status open. We study a precise weighted-mixture barycenter functional of uncertainty laws and identify exactly what its reported means and variances determine on open-book factors. This is a partial response in the authors' intended direction. It is not a complete confidence procedure on general BHV space.

## Established results explicitly credited

| Primary source | Relevant established content | Boundary in this work |
| --- | --- | --- |
| Sturm, *Probability measures on metric spaces of nonpositive curvature* (2003), https://doi.org/10.1090/conm/338/06080; author PDF https://www.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Karl-Theodor_Sturm/papers/paper41.pdf | Spider barycenters, nonpositive-curvature probability, and a tripod example showing failure of replacing laws by their means | The basic mean formula and nonassociativity are not claimed as new |
| Hotz et al., *Sticky central limit theorems on open books* (2013), https://doi.org/10.1214/12-AAP899; https://arxiv.org/pdf/1202.4267 | Folded coordinates and sticky mean asymptotics | Folded geometry and stickiness are background |
| Willis–Bell, *Uncertainty in phylogenetic tree estimates* (2018), https://doi.org/10.1080/10618600.2017.1391697; https://arxiv.org/pdf/1611.03456 | Log-map uncertainty model; §4.1 distinguishes visualization contours from confidence or prediction sets | We do not claim to introduce uncertainty weighting or log-map covariance modeling |
| Lammers–Nye–Huckemann, *Statistics for phylogenetic trees in the presence of stickiness* (2024), https://arxiv.org/abs/2407.03977 | Nearby sticky-edge and two-sample statistical inference | Different inferential target; no claim to replace or subsume those methods |
| Andrew Wood, *Empirical likelihood methods for Fréchet means on open books*, official Harvard CMSA Geometry and Statistics abstract (17–19 November 2025), https://cmsa.fas.harvard.edu/event/geostat_2025/ | Empirical-likelihood inference and nonregular Wilks phenomena | Our confidence statement only transfers a supplied score calibration; it is not a new EL theorem |
| Billera–Holmes–Vogtmann, *Geometry of the space of phylogenetic trees* (2001), https://doi.org/10.1006/aama.2001.0759 | BHV orthants, split compatibility and metric geometry | Cited background; not reconstructed in Lean |
| Owen–Provan, *A fast algorithm for computing geodesic distances in tree space* (2011), https://doi.org/10.1109/TCBB.2010.3 | Common-edge separation and product geometry of BHV geodesics | Supplies the metric bridge from explicit tripod products to the tree-space application |

## Candidate contribution retained after screening

The audit found no matching theorem giving the entire sharp identified set for a mixture barycenter from each study's intrinsic mean and variance, including exact interior attainment. The new claim combines:

1. The explicit interval `[max(0,L),U]`, the forced origin case, and impossibility of a ray flip.
2. At most three nonzero-weight atoms per study attaining every point, uniformly over the number of rays.
3. Exact universal pooling equivalence through folded first moments, and a sharp score-error bound with conditional calibrated coverage transfer.
4. Products with arbitrary numbers of factors, possibly different page counts, and per-factor summary information without observed-coordinate independence.

The “new” designation is provisional pending expert review. The mathematical argument is elementary once the correct information-loss target is posed; it does not rest on presenting the known spider barycenter formula as a discovery.

## Direction changes and stopped work

The second batch first screened old optimization, mean, and algebraic-complexity questions. Miller's unbounded-degree vistal-component question would require a new geometric construction beyond the known high-degree geodesic examples; no resolution was claimed. General sticky testing and stratified CLTs had substantial recent overlap, so they were not selected. The precise Willis summary-identification route yielded a complete arbitrary-size statement and was pursued.

An early computational check expanded many symbolic radical cases unnecessarily. It was stopped and replaced with exact rational cases covering the branch structure plus a focused nonsquare endpoint case. This changed only the regression workload; no theorem depends on those finite checks.

## Remaining open work

- Full confidence inference incorporating tree-estimation error on unrestricted BHV space.
- Calibration of the uncertainty laws or folded-score bands under a specified biological sampling/dependence model.
- Sharp product identification when only total, rather than per-factor, variance is reported; variance allocation couples the factors.
- A full Lean measure-to-moments bridge for arbitrary finite-second-moment probability laws. Analytically, radial integrability, Jensen/Cauchy–Schwarz, the zero-expectation implication, and the same quadratic expansion give the extension, with finite extremizers still sharp.
- Lean elaboration/kernel checking and independent human peer review. No compilation or external submission has been performed.
