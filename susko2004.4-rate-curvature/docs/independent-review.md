# Independent audit: susko2004.4

Reviewed the draft paper and all canonical Lean modules as of this record. No mathematical error or material paper-to-source mismatch found. No Lean compiler, kernel check, Comparator or NanoDa was run; tactic/elaboration completion remains untested.

## Mathematical checks

The derivative identity is for the actual correction, not an assumed proxy: g=beta(exp(-log L/beta)-1), L>0. With L'=-M1 and M1'=-M2, the second derivative is L^(-1/beta)*[(beta+1)M1^2-beta L M2]/(beta L^2). For two atoms the numerator factors as U^2 H(V/U) with the stated quadratic.

The completed-square identity, discriminant threshold, ordered positive roots, all strict/zero signs, zero-rate atom, monotone odds and exact crossing times are correct. The decision table counts only positive-distance sign changes, handling both time-zero roots and the double-root tangency. The rational mean-one example and exact curvature values match direct substitution.

For finite positive support, the mean and variance bound, exponentially tilted tail bound, and explicit threshold T imply actual eventual positivity of g''. Repeated minimum atoms must be merged; the paper now states this. The single-rate case has C=0, and the Lean total-log definition of tailTime agrees with paper's explicit T=0 branch. Suggested making beta>0 explicit again in the finite-support theorem and adding the trivial tailTime_zero bridge.

The practical classifier's exact rational branch decisions are correct. Approximate radicals/logarithms are display-only mathematically; suggested protecting output from float overflow for extreme rational inputs.

## Source correspondence

Theorem 1: two_rate_curvature, mass_ratio_eq_odds, sign/quadratic/root declarations, odds_strictAnti/at_crossing/crossing_iff and crossing_positive.
Theorem 2: rational_witness and rational_witness_values.
Variance lemma: finite_variance_bound.
Finite-support theorem: finite_gamma_second_derivative, finite_tilted_tail_bound, finite_exponential_tail_certificate and finite_eventual_convexity.

The sign table is a direct consequence of the formal sign classifier plus strict monotonicity and crossing inverse. It is not represented as a separate finite-state machine theorem; the paper makes this deduction clear.

Pinned Mathlib API source checks confirmed HasDerivAt.fun_sum, const_mul, mul_const, div_const and sub_const signatures. No mismatch found in those uses.

## Literature and repository scope

The exact question has no prior named directory or PR attempt among 286 PRs and 307 branch roots. I read the full prior susko2004.1 paper from PR11, not just its title; it treats fixed single-rate K80/HKY/TN93 underestimation and optimum brackets, not this gamma-curvature question.

Soubrier2012 DOI10.1093/molbev/mss140 already gives the correction map, local variance behavior and divergent corrected/true distance ratio for finite positive true rates. Those are not novel. Susko2004 and McTavish2015 already establish broad curvature-related topological inconsistency results. Ferretti2026 DOI10.1093/sysbio/syag037 concerns continuous true Gamma fitted by equal-weight discrete Gamma and has a different fitting direction. The present candidate novelty is only the all-distance two-atom sign classification and explicit finite-support second-derivative tail certificate. No identical theorem located; no exhaustive novelty guarantee.

Curvature is not the same as over/underestimation g(t)-t. The paper keeps these distinct and does not claim every quartet at a given distance is inconsistent.

## Reviewed file hashes
- lean/RateCurvature/Calculus.lean: `7b1a9fa70fdc23b1489c2eba401b924d4dcb4db508081ecaadfbacd41d58709e`
- lean/RateCurvature/Defs.lean: `c2b8d3394c77a69e55780ad396828587666fccafae0b65da9d44e08b5b6012b7`
- lean/RateCurvature/FiniteRates.lean: `209471b41d88b8309e50ab7525fb2071824198145ae007d25ef603caae55b1b6`
- lean/RateCurvature/Main.lean: `79ee0adf16c72738f002c30b7af779b303c9e224980b36e76a569fecba5090d9`
- lean/RateCurvature/Quadratic.lean: `d0870780767932ec3797220c2163f4cc3b41d1d7806a0c74a9f6440e072dc165`
- docs/paper.tex: `8d4803303ccb3b1ba37508abc55083defd262068789a9ce66a9ad8256ea61920`


## Final packaging note

The review above records the versions examined during development. The final package incorporates the reported small corrections (explicit parameters and zero-branch convention where relevant), typography fixes, and robust optional numeric display. Final-file hashes are recorded in `MANIFEST.sha256`. Both six-page PDFs were rebuilt and every page visually inspected; neither has overfull boxes or unresolved references. Lean compilation, kernel verification and Comparator remain unexecuted.
