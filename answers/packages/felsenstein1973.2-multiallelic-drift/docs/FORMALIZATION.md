# Proof map

The labels refer to the [manuscript](paper.tex). The [proof dependencies](paper_routes.tsv) list the results cited by each proof.

## Dominance and neutral drift of a quantitative character

The ordered-sample model, exact moments, heritability limit, differential bias, backward pair recurrence, zero-drift criterion and exact projection error hold for arbitrary finite allele laws and symmetric genotype values. Lean proves characteristic-function convergence for a single increment and for independent contrasts with possibly different limiting founder laws. Weak convergence follows by the continuity theorem in the manuscript. A long-term Brownian process requires extra hypotheses.

The proof uses diagonal and pair orthogonality, a second-moment bound for the characteristic-function error and a finite sum of complex Taylor limits. Count enumeration checks the identities at boundary laws and at zero additive variance. The audit traces library and Solution dependencies and the comparator checks each declaration in the proof map.

[Challenge](../lean/palomar/Drift/Challenge.lean) · [Solution](../lean/palomar/Drift/Solution.lean) · [Comparator](../lean/palomar/Drift/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| mom | [`DriftChallenge.bias_component`](../lean/palomar/Drift/Solution.lean#L12) |
| mom | [`DriftChallenge.sample_centered`](../lean/palomar/Drift/Solution.lean#L15) |
| mom | [`DriftChallenge.exact_mean`](../lean/palomar/Drift/Solution.lean#L22) |
| mom | [`DriftChallenge.exact_variance`](../lean/palomar/Drift/Solution.lean#L26) |
| rate | [`DriftChallenge.heritability_limit`](../lean/palomar/Drift/Solution.lean#L34) |
| rate | [`DriftChallenge.near_frequency`](../lean/palomar/Drift/Solution.lean#L41) |
| finite | [`DriftChallenge.coalescence_step`](../lean/palomar/Drift/Solution.lean#L46) |
| finite | [`DriftChallenge.finite_horizon`](../lean/palomar/Drift/Solution.lean#L50) |
| finite | [`DriftChallenge.zero_drift_iff`](../lean/palomar/Drift/Solution.lean#L54) |
| gauss | [`DriftChallenge.projection_error`](../lean/palomar/Drift/Solution.lean#L58) |
| gauss | [`DriftChallenge.branch_limit`](../lean/palomar/Drift/Solution.lean#L66) |
| gauss | [`DriftChallenge.contrast_limit`](../lean/palomar/Drift/Solution.lean#L74) |
| gauss | [`DriftChallenge.gaussian_contrast`](../lean/palomar/Drift/Solution.lean#L85) |
