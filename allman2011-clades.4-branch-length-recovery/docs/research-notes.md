# Research log and parked questions

## Original question and source review

Allman, Degnan, and Rhodes, *Determining species tree topologies from clade probabilities under the coalescent*, Journal of Theoretical Biology 289 (2011), 96–106, Section 7, asks whether species-tree branch lengths are identifiable from marginal clade probabilities, including extra parameters when multiple individuals are sampled per species.

- Original paper and discussion: https://doi.org/10.1016/j.jtbi.2011.08.006
- Author-hosted original PDF: https://jarhodesuaf.github.io/papers/YJTBI6577Clades.pdf
- Kingman's equal-pair coalescent: https://doi.org/10.1016/0304-4149(82)90011-4
- Later general forward monophyly algorithm, Mehta, Bryant, and Rosenberg (2016): https://pmc.ncbi.nlm.nih.gov/articles/PMC4961160/
- Later joint-monophyly extension, Mehta, Steel, and Rosenberg (2022): https://doi.org/10.1089/cmb.2021.0647

Targeted primary-source searches on 2026-11-29 found general forward calculations and the original inverse question. This was not an exhaustive literature review, and we do not claim that absence of a retrieved later resolution establishes priority.

## Route taken

The initial approach used an additional anchor-deletion probability and a positively reweighted Bernoulli family. Mean-map injectivity gives global recovery for interior coordinates, but the extra observation and log-odds argument are unnecessary.

The stronger route retained here studies the sum of deletion marginals over *every* coordinate subset. Its exact Boolean vertex slope is positive with a uniform lower bound on selected coordinates, and nonpositive off the selected set. Finite coordinate replacement then proves an inverse ℓ1 bound directly for the r raw probabilities on the entire closed cube. The superseded exponential-family code was removed from the main project to keep the manuscript and proof chain focused.

## Established

1. Counted Kingman complement-survival recurrence and its exact rational solution.
2. The pre-root merged-cherry obstruction as actual finite tip-set incompatibility.
3. The exact independent-cherry mixture and subset-sum form.
4. Uniform selected/unselected vertex bounds, including boundary coordinates.
5. Exact Bernoulli coordinate decomposition and finite-coordinate telescoping.
6. Closed-cube global injection from r raw marginal probabilities and explicit inverse constant.
7. Actual positive coalescent-length identification and a residual certificate.
8. Optional endpoint detection with the anchor-deletion normalization.

## Remaining open or deliberately parked

- **General positive-length binary topology.** The root in this class is multifurcating when `r+s>2`; positive internal resolutions destroy the independent root-entry split model. A speculative generic-Jacobian argument near infinite edges was not developed into a valid proof and is not a claim.
- **No singleton anchors.** At `s=0` the proven uniform bound vanishes. The local sign structure suggests an injectivity argument using strictness away from exceptional all-split configurations, but it is not included.
- **Certified global iteration.** A clipped update based on `x+τ(q−Q(x))` may yield a contraction once suitable coordinatewise and column-sum bounds are proved. The scaling `τ=(r+s)(r+s+1)/2` is suggested by the diagonal slope bound. No contraction or iteration-complexity theorem is claimed.
- **Statistical calibration and estimated gene trees.** The present question is deterministic identifiability from exact marginal probabilities. Observation noise, gene-tree estimation error, and data-dependent topology selection need separate assumptions and analysis.
- **Uniform bounds for lengths.** The logarithmic transformation is ill-conditioned at `x=0`; the proved stability statement is for split probabilities.

## Verification distinction

The draft Lean sources have been reviewed without compilation, as requested. Exact rational and actual-block computations were run independently. Standalone target synchronization is textual. These activities are not a kernel check, an axiom audit, or a comparator run.
