# Paper–proof correspondence

All declarations below are in namespace `TkfComposition`. The independent Palomar copies use `TkfCompositionChallenge`. The 64 target signatures and all canonical definitions are synchronized by `lean/scripts/generate_submission.py --check`.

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
| Lemma 3.3: actual cubic length jets | `length_geometric_inverse_jet`, `length_cumulants_add`, `length_family_jet`, `root_length_jet_moments` | Third derivative product rule, explicit inverse-denominator jet and actual family-product induction; no assumed length moment map. |
| Lemma 3.3: regular length and rate inverse | `length_discriminant`, `length_beta_inverse`, `length_c_inverse`, `ancestor_length_inverse`, `length_fibres`, `scaled_indel_inverse`, `critical_indel_inverse`, `indel_c_pos` | Exact positive-root selection; complete injectivity; scaled-rate reconstruction including criticality and zero deletion. The noncritical identification theorem is credited prior work. |
| Theorem 3.4: unknown length/indel inputs | `joint_root_fibres`, `all_root_fibres`, `joint_scaled_root_fibres` | Equality of actual cubic length jets first identifies unequal root lengths and indel inputs; the existing concrete count-jet fibre theorem then identifies composition/counts/attenuation. Empty roots are a full separate fibre. No equal-length hypothesis remains. |
| Proposition 4.1: first moments insufficient | `first_moment_collision` | Explicit equality at two different interior reset probabilities and positive attenuations. Physical rate substitution is stated and checked in the paper. |
| Proposition 4.1: positive insertion and nonempty root are essential | `no_insertion_collision`, `empty_pgf` | Equality of the entire projected rational PGF for all ancestral lengths and arguments; empty product is one. |
| Proposition 4.1: sensitivity | `composition_error_bound` | Exact error difference followed by the real triangle inequality and positivity of the denominator. |
| Lemma 5.1: actual cubic count jets and boundary inverse | `count_family_jet`, `root_count_jet_moments`, `no_birth_root_observable`, `no_birth_mean`, `no_birth_spread`, `no_birth_skew`, `no_birth_discriminant`, `no_birth_spread_zero_iff`, `no_birth_spread_pos_iff`, `no_birth_decay_inverse`, `no_birth_count_inverse`, `no_birth_composition_inverse` | Concrete factor-list third jets, centered slope moments, exact positive square root and count/composition inverse. |
| Theorem 5.2: scalar/binary zero-insertion fibres | `no_birth_fibres`, `no_birth_endpoint_cumulants`, `no_birth_endpoint_equal`, `no_birth_no_reset`, `no_birth_endpoint_pgf`, `no_birth_no_reset_pgf` | Complete interior/endpoint split, composition invisibility at zero substitution, and exact full-PGF certificates. Moment-to-law interpretation uses the stated standard PGF background. |
| Corollary 5.3: mixed alphabet roots | `no_birth_mixed_alphabet_fibres`; `no_birth_family_pgf` for the monochromatic discussion | Both compared count vectors explicitly satisfy each coordinate < M and some coordinate > 0. No unrestricted alphabet theorem is silently substituted for this hypothesis. |

## Formal model boundary

The probability background is the no-immortal-link branching process of the cited source. Its standard first-event/backward-equation characterization, nonexplosion and uniqueness, and the correspondence of PGF derivatives with factorial cumulants are not constructed inside Lean. The new general-alphabet formula is checked by its explicit backward-equation residual and initial values, and its second-moment map and cubic length map are derived by concrete jet products. Thus the development does not replace the desired inverse by an assumed injectivity or assumed moment identity.

The source's binary PGF is cited background. The Lean algebra proves the result for a larger domain with real counts `0 ≤ a ≤ M`, positive `M,beta,c,d`, and probabilities in `[0,1]`. The root-list theorem specializes to actual natural counts. The new joint theorem identifies scaled rates and includes criticality, zero deletion and `nu=0`; arbitrary substitution matrices and long indels are excluded.

The reference Python program, its arithmetic-operation count, stochastic-process construction, and ancestral-order interpretation are not claimed as extracted or kernel-verified executable semantics. They do not add an unproved numbered mathematical result to the paper. The Lean files and Solution contain complete proof scripts, but they have not been elaborated or checked by a kernel in this round.

## Joint extension and attribution

The cubic length map is established from actual family jets before any inversion. Its three-moment identifiability off criticality was already proved by Xue–Legried–Fan; the regular parameterization is included to make the combined unknown-composition theorem concrete and independently reviewable. Related critical birth–death–immigration work in prior repository PR #42 is credited, not claimed as a new question. The all-root joint fibre statement removes known `M,beta,c` and compares arbitrary root words of potentially different lengths.

The full joint reference inverse uses exact rational/algebraic validation of length, composition and integer counts. Its logarithmic rates are high-precision evaluations. It is not a sample-moment projection method and is not extracted from Lean.

## Published ordered-reconstruction consequence

The paper separately notes that, on the original strict-positive/full-support/noncritical binary domain, the new inverse supplies the formerly known composition input to Xue–Legried–Fan Theorem 4. Ordered reconstruction then follows from that published theorem using the **full sequence law**, not count moments alone. The published theorem and its stochastic-semigroup interpretation are cited background and are not included among the 64 new finite-jet targets. Critical and zero-deletion order recovery are not asserted.
