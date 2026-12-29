# Paper–Lean map

All proof files are under `lean/BootstrapCalibration/`. Status throughout:
**source-reviewed draft; not compiled or kernel checked**.

| Paper | Exact scope | Lean source/declarations |
|---|---|---|
| Proposition 1 | Concrete four-hidden-state CFN pruning, complement symmetry, all eight classes, normalization and positive ordered-pattern probabilities | `Model`: `complement_symmetry`, `quartet_classes`, `class_normalization`, `rawPattern_pos` |
| Theorem 2 | Globally maximizing clipped profile for all nonnegative counts, including zero counts and endpoint optima | `Profile`: `log_tangent`, `logObjective_tangent`, `score_identity`, `profile_certificate`, `profile_solver` |
| Theorem 3 | Inactive profiles equal the star value; active profiles strictly improve it; active larger counts strictly beat smaller counts | `Selector`: `inactive_profile`, `active_point`, `active_profile`, `active_profile_order` |
| Theorem 4 | Actual likelihood factorization, profiling monotonicity, normalized profile, strict count ranking and exact iid resampling | `Model`: `likelihood_factorization`, `profile_informative`, `normalized_likelihood`; `Calibration`: `power_strict`; `Bootstrap`: `bootstrap_bounds`, `unanimous_bootstrap`; `Defs`: `bootstrapRec` |
| Theorem 5 | Selected profile at least one third, sharp one-sided upper bound, exact unanimous gap, every-length finite family and arbitrary precision, positive-parameter realization | `Calibration`: `selected_profile_bounds`, `one_sided_gap_upper`, `unanimous_gap`, `geometric_power_bound`, `long_unanimous_gap`, `sharp_gap_arbitrary_length`; `Model`: `small_contrast_realization`, `small_contrast_admissible` |
| Theorem 6 | Same bootstrap recursion transformed to a binomial sum; central tie event; polynomial-factor exponential separation and finite rational CFN realization | `TieEvent`: `bootstrap_binary_formula`, `binomial_normalized`, `binary_failure_eq_recursion`, `binary_empirical_failure`, `central_binomial_lower`, `tie_event_lower`, `tie_polynomial_lower`, `sharp_exponential_bootstrap`; `Calibration`: `exponential_profile_bound`; `Model`: `finite_parameter_witness` |

The submitted exponential theorem uses the division-free inequality

`[r²(8/9)³]^m (1 − RP) ≤ 4(6m+1)(1 − BS)`.

`exponential_profile_bound` also proves `1 − RP > 0`, so the paper's ratio
statement is equivalent. The common topology-independent likelihood factors
are explicitly present before cancellation.

## Implementation and standard-background boundary

`checks/calibrate.py` is an exact rational implementation, not extracted Lean.
Its full-pattern correctness follows mathematically from Theorem 3 and
conditioning a multinomial count vector; its optimized loop and operation
counts are not formalized. Independent tests compare it with direct enumeration
using actual rational likelihood maxima. The informative-only finite probability
law and its binomial specialization are formalized.

The correspondence concerns this constrained model. No unrestricted estimator,
typical-data probability theorem, Bayesian posterior theorem, or novelty theorem
is encoded or claimed.
