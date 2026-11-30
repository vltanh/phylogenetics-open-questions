# Formal scope and statement map

**Status: Claimed**, as specified in [STATUS.md](../STATUS.md). The supplied Lean is a source-reviewed draft and has not been compiled or kernel checked.

## What the formal model contains

`Defs.lean` gives the literal four-letter JC channel, the 64 total-zero Klein-group character indices, integer Walsh signs, the finite Fourier inverse, both empirical-beta conventions, and rooted posterior weights. All definitions are copied verbatim into the independent Challenge.

`ContinuationData` contains the two future discounted-character values for each index and their bounds in `[0,1]`. `continuationTable` then **calculates** the first two Yule phases: its zero coefficient is 1, its three first-cherry coefficients use the pair Laplace transform, and each other coefficient uses the explicit competing-clock expression. It does not take a Fourier remainder or score gap as a field.

`continuation_density_certificate` and `continuation_log_certificate` prove the 192 and 512 bounds for every such continuation model. The more general `prior_density_certificate`/`prior_log_certificate` take coefficient identities as premises and derive the same bounds. These alternatives are useful for identifying a concrete prior table.

## Standard process interpretation outside the formal construction

The manuscript supplies these interpretations explicitly:

1. Conditional JC character coefficients are gene-tree edge-discount products, so their future expectations lie in `[0,1]`, and Fourier inversion gives the pattern table.
2. In the inference MSC with constant pair coalescence rate, the first-cherry pair coefficient is the displayed Laplace transform. Conditioning on the sole possible merger before the second speciation gives `twoPhaseCoefficient`. Later times and coalescences are precisely the two bounded continuations.
3. A genuine MSC–JC pair correlation is a positive expected path fidelity. The formal finite JC attenuation identity then gives the terminal-extension moments.
4. The six sorted log-distance estimates are continuous at a positive population correlation vector. The paper proves beta and score convergence using this and the formal finite-sum continuity theorem. No independence between beta and the empirical frequencies is required.
5. The strong law for independent coalescent sites supplies empirical-frequency convergence. More generally the theorem applies whenever that convergence holds.
6. The finite rooted candidate set has 3 balanced and 12 caterpillar roots. Each unrooted split has 5 roots; the paper checks the cherry relation to the split. The formal posterior theorem works for any finite candidate type and any selected bad-root set.

The complete graph-based genealogy probability space, its integration/pruning semantics, the strong law, and the continuity of the sorting operation are not newly constructed in Lean. The final analytic theorem's `herr`, pair-moment, and score-convergence premises are discharged mathematically by the preceding model-specific derivation; they are not represented as custom axioms or claimed to be elaborated process semantics. In particular, it never assumes the wrong-tree conclusion.

## Numbered result correspondence

| Paper result | Lean declarations | Exact boundary |
|---|---|---|
| Lemma 2.1: first-cherry remainder | `fourier_counts`, `cherry_character_sum`, `first_order_density`, `noncherry_has_two_charges`, `cherry_error_identity`, `cherry_coefficient_error`, `race_value_bound`, `two_phase_bound`, `density_remainder`, `prior_density_certificate`, `continuation_density_certificate`, `balanced_density_remainder` | Explicit MSC interpretation of bounded continuations and Fourier inversion as above |
| Lemma 2.2: log and mean error | `log_density_remainder`, `balanced_statistic_bound`, `finite_mean_error`, `score_error`, `prior_log_certificate`, `continuation_log_certificate` | No extra probabilistic premise beyond a finite probability vector |
| Lemma 3.1: terminal-extension pair moments | `pair_attenuation`, `pair_mean_identity` | Positivity/path representation of actual MSC pair correlation and logarithmic distance interpretation |
| Lemma 3.2: empirical beta | `empirical_denominators`, `empirical_beta_comparison`, `empirical_denominator_lower`, `empirical_beta_upper` | Input is a sorted nonnegative six-vector; both printed conventions are literal definitions |
| Lemma 4.1: population gap | `long_branch_score_gap`, `candidate_score_gap` | Candidate-table log error and pair moments are explicit inputs, derived in preceding paper lemmas |
| Lemma 4.2: data and posterior limit | `estimated_score_tendsto`, `posterior_mass_nonnegative`, `posterior_gap_bound`, `eventual_score_gap`, `grouped_posterior_vanishes` | Input frequency and hyperparameter convergence; positive continuous candidate tables |
| Theorem 4.3: inconsistency | `lily_long_branch_inconsistency` and preceding certificates | Final theorem assembles explicit finite-law/log/moment/convergence inputs; MSC and SLLN interpretation is recorded above |
| Corollary 4.4: finite universal region | `exp_negative_threshold`, `terminal_threshold`, empirical-beta and gap declarations | Positivity of actual slow correlation and continuity of the parameterized model establish applicability and openness |

Additional supporting targets are `sign_abs`, `zero_sign`, `pair_statistic_bound`, `retention_bounds`, and `coefficient_scale_bounds`. All 39 public theorem statements are independent Palomar targets. Private helper lemmas have full supplied proofs and are not separate targets.

## Verification distinction

- **Source checked:** all 39 signatures and shared definitions match exactly; solution files contain no admissions/custom axioms; pins are checked; relevant Mathlib declarations were inspected.
- **Independent exact arithmetic:** the partition recursion verifies 1,024 coefficients and 4,096 probabilities. The moderate witness uses only outward rational interval comparisons, with exact exponential/logarithm remainder bounds. These Python certificates are outside Lean's kernel and do not replace the analytic theorem.
- **Supplementary numerical calculations:** 26 floating-point rows show the transition under the two beta conventions. They are not used in any proof.
- **Pending:** Lean elaboration, kernel validation, runtime axiom dependency audit, Comparator, NanoDa, Palomar submission, and human peer review.

The independent Challenge imports only Mathlib and repeats the definitions and 39 target statements. Its 39 intentional holes define the problems. The Solution imports the complete library; neither it nor that library contains holes. The generator mechanically audits all of these distinctions without invoking Lean.
