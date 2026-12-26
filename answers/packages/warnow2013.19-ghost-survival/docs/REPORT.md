# Proof correspondence

[Warnow, §6.5.2.4, p. 129](https://doi.org/10.1007/978-1-4471-5298-9_6) asks for a way to separate reticulation from other explanations of incongruence. The [manuscript](paper.pdf) treats onset and survival curves in a restricted coalescent model. [Pang and Zhang](https://doi.org/10.1093/sysbio/syad077) discuss timing information in ghost introgression on a trio.

## Identification

[Defs](../lean/GhostSurvival/Defs.lean) specifies a pure marginal law and the single-donor model. [Model](../lean/GhostSurvival/Model.lean) describes the finite basal mixture, test cutoff and rejection rule. Root attainment means some pair begins sharing a population at the sampled root. With this hypothesis the observed onset matrix determines the root. A tree supplies compatible divergence ages. Recovering the clusters from such ages is the tree interpretation in the paper.

For an affected pair the centered survival ratio is a sum of capped linear functions. More precisely, with $x(t)=1/J(t)-1$ the identity is

$$
S_Q(t)/J(t)-S_Q(b)=\sum_g w_g x(\min(t,g)).
$$

The finite-support argument uses successive differences. It identifies the total probability at each age, including zero away from the support. Routes with a common age cannot be separated by these curves. For a general finite measure on ages strictly beyond the sampled root, [Profile](../lean/GhostSurvival/Profile.lean) proves that the right slope in the transformed clock gives the strict tail. The clock is measurable and strictly increasing past the root. No density or moment condition on the measure is needed. The secant bounds allow additive errors at either endpoint of the centered profile with known clock. The conversion from the general survival mixture to this integral, the general-mixture application of the test and the full timed genealogy equivalences in Proposition 3 are manuscript arguments.

## Finite-locus test

The empirical survivor uses strict exceedances. For an order statistic, the number of strictly smaller reports is at most the outlier allowance. This handles ties when bounding the cutoff from the left. The power proof uses continuity of the true survivors. A shift bound at the specified error radius suffices and is automatic at zero radius.

The probability theorems assume the per-pair empirical tail bound from [Massart's Dvoretzky–Kiefer–Wolfowitz inequality](https://doi.org/10.1214/aop/1176990746) and an event bounding outliers with a pair spanning the root. The probability argument is a union bound and needs no independence between pairs. The coalescent interpretation supplies the spanning property almost surely. The paper explains the independent-locus hypothesis and pointwise consistency.

## Lean declarations

The comparison namespace is `GhostSurvival`. Each corresponding proof lives in `GhostSurvivalProof`.

| Manuscript | Declaration | Library |
|---|---|---|
| Theorem 1 | `native_determinant_vanishes` | [Marginals](../lean/GhostSurvival/Marginals.lean) |
| Theorem 1 | `onset_preserved` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 1 | `ghost_determinant` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 1 | `recipient_by_conditional_survival` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 1 | `donor_age_ratio_plateau` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 1 | `inheritance_from_pre_donor_survival` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 4 | `calibrated_empirical_survival` | [Calibration](../lean/GhostSurvival/Calibration.lean) |
| Theorem 4 | `postroot_order_statistic` | [Calibration](../lean/GhostSurvival/Calibration.lean) |
| Theorem 4 | `determinant_with_estimation_error` | [Calibration](../lean/GhostSurvival/Calibration.lean) |
| Theorem 1 | `full_plateau` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 1 | `centered_inheritance` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 1 | `exact_identification` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 2 | `mixed_onsets` | [Marginals](../lean/GhostSurvival/Marginals.lean) |
| Theorem 2 | `centered_profile` | [Marginals](../lean/GhostSurvival/Marginals.lean) |
| Theorem 2 | `mixed_normalized` | [Marginals](../lean/GhostSurvival/Marginals.lean) |
| Theorem 2 | `finite_profile_injective` | [Identify](../lean/GhostSurvival/Identify.lean) |
| Theorem 2 | `mixture_identifiable` | [Identify](../lean/GhostSurvival/Identify.lean) |
| Theorem 2 | `pure_excluded` | [Single](../lean/GhostSurvival/Single.lean) |
| Theorem 2, arbitrary ages | `profile_tail` | [Profile](../lean/GhostSurvival/Profile.lean) |
| Theorem 2, arbitrary ages | `general_profile_injective` | [Profile](../lean/GhostSurvival/Profile.lean) |
| Theorem 2, arbitrary ages | `profile_secant` | [Profile](../lean/GhostSurvival/Profile.lean) |
| Theorem 4 | `shift_calibration` | [Calibration](../lean/GhostSurvival/Calibration.lean) |
| Theorem 4 | `cutoff_after_root` | [Calibration](../lean/GhostSurvival/Calibration.lean) |
| Theorem 4 | `cutoff_survival` | [Calibration](../lean/GhostSurvival/Calibration.lean) |
| Theorem 4 | `unique_cutoff` | [Scan](../lean/GhostSurvival/Scan.lean) |
| Theorem 4 | `finite_scan` | [Scan](../lean/GhostSurvival/Scan.lean) |
| Theorem 4 | `calibrated_size` | [Power](../lean/GhostSurvival/Power.lean) |
| Theorem 4 | `mixture_power` | [Power](../lean/GhostSurvival/Power.lean) |
| Theorem 4 | `one_donor_power` | [Scan](../lean/GhostSurvival/Scan.lean) |
| Theorem 4 | `false_positive_bound` | [Probability](../lean/GhostSurvival/Probability.lean) |
| Theorem 4 | `false_negative_bound` | [Probability](../lean/GhostSurvival/Probability.lean) |

## Kernel checks

The [axiom audit](../lean/scripts/Audit.lean) checks every declaration in the library and Solution. The allowed axioms are propositional extensionality, classical choice and quotient soundness. Local Comparator accepted the Solution against the Challenge with Lean, NanoDa and verified Con-Ron.
