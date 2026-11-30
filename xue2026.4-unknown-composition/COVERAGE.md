# Paper–proof correspondence

All declarations below are in namespace `TkfComposition`. The independent Palomar copies use `TkfCompositionChallenge`. The 29 target signatures and all canonical definitions are synchronized by `lean/scripts/generate_submission.py --check`.

| Paper statement | Lean declarations | Proof correspondence |
|---|---|---|
| Lemma 2.1: family PGF and backward residual | `family_initial`, `family_mean`, `family_backward_identity` | Explicit rational functions, weighted cancellation, quotient-rule residual; no inverse hypothesis. |
| Lemma 2.1: second jets of ancestor products | `geometric_inverse_jet`, `family_jet`, `jet_cumulants_add`, `root_jet_moments` | Ordinary second derivative product rule, affine/geometric factor jets, then induction over the actual list of ancestor symbols. |
| Theorem 2.2: composition inverse | `mean_formula`, `composition_identity`, `composition_inverse` | Expansion of the two numerator slopes and cancellation against the known positive denominator. |
| Theorem 2.2: contrast and root count | `contrast_mean_formula`, `contrast_square_formula`, `contrast_quadratic`, `count_inverse` | Exact quadratic identity and division by positive attenuation. |
| Theorem 2.2: attenuation and substitution rate | `rate_inverse_interior`, `rate_inverse_zero`, `rate_inverse_one`, `substitution_inverse` | The same positive-root formula, endpoint ratios, and logarithm identity. Supporting proofs establish positivity and uniqueness. |
| Theorem 3.1: exact scalar fibres | `contrast_zero_iff`, `scalar_fibres` | Zero contrast iff a silent boundary; otherwise positive-root uniqueness via `(A d e+S)(d-e)=0`. |
| Theorem 3.1: every finite alphabet | `alphabet_point_fibres` | Apply scalar fibres coordinatewise; the simplex normalization makes simultaneous silence exactly a point mass with a matching monochromatic ancestor. The helper `silent_coordinates_iff` proves that equivalence. |
| Theorem 3.1: full-law boundary | `silent_pgf`, `silent_family_pgf` | The actual rational family PGF is independent of attenuation on the exceptional family. |
| Corollary 3.2: actual root-list observations | `root_composition_inverse`, `root_fibres` | Substitute the proved list-product jet map; `count_symbol_le_length` proves admissibility of all counts. |
| Proposition 4.1: first moments insufficient | `first_moment_collision` | Explicit equality at two different interior reset probabilities and positive attenuations. Physical rate substitution is stated and checked in the paper. |
| Proposition 4.1: positive insertion and nonempty root are essential | `no_insertion_collision`, `empty_pgf` | Equality of the entire projected rational PGF for all ancestral lengths and arguments; empty product is one. |
| Proposition 4.1: sensitivity | `composition_error_bound` | Exact error difference followed by the real triangle inequality and positivity of the denominator. |

## Formal model boundary

The probability background is the no-immortal-link branching process of the cited source. Its standard first-event/backward-equation characterization, nonexplosion and uniqueness, and the correspondence of PGF derivatives with factorial cumulants are not constructed inside Lean. The new general-alphabet formula is checked by its explicit backward-equation residual and initial values, and its second-moment map is derived by concrete jet products. Thus the development does not replace the desired inverse by an assumed injectivity or assumed moment identity.

The source's binary PGF is cited background. The Lean algebra proves the result for a larger domain with real counts `0 ≤ a ≤ M`, positive `M,beta,c,d`, and probabilities in `[0,1]`. The root-list theorem specializes to actual natural counts. Critical rates and `nu=0` enter by their explicit parameter substitution; arbitrary substitution matrices and long indels are excluded.

The reference Python program, its arithmetic-operation count, stochastic-process construction, and ancestral-order interpretation are not claimed as extracted or kernel-verified executable semantics. They do not add an unproved numbered mathematical result to the paper. The Lean files and Solution contain complete proof scripts, but they have not been elaborated or checked by a kernel in this round.
