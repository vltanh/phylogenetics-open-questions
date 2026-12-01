# Paper/source alignment and verification record

Result status: **Partial**. Review date: 2026-11-29. All Lean claims below describe source-reviewed, uncompiled proof drafts.

## Correspondence

| Paper component | Source declarations | Exact boundary |
|---|---|---|
| Two fixed caps | `positive_cap_geometry`, `negative_cap_geometry`, `cap_volume`, `cap_volume_pos`, `cap_log_separation` | General real inner-product geometry and finite-dimensional Lebesgue volume. The cap gap and positive mass are proved. |
| Scalar information lemma | `hell_kernel_separated`, `hell_kernel_le_kl`, `kl_kernel_upper` | Literal exponential functions; no abstract information-separation assumption. |
| Identification with density divergences | `density_log_ratio`, `density_hellinger_identity`, `normalized_kl_identity` | Actual logarithms/square roots, with positivity, normalization and integrability stated. |
| Local quadratic information | `arbitrary_direction_patch_lower`, `local_coefficient_pos`, `hell_integral_le_kl`, `normalized_kl_upper`, `normalizer_bound`, `full_log_ratio_bound` | The chart's measurable volume inclusion and within-patch distance identities are structural inputs. The lower coefficient, direction choice, density mass and arbitrary-normalizer sign split are proved. |
| Globalization and quartet coverage | `globalize_quadratic`, `information_from_coverage` | Quantitative globalization and finite-sum arithmetic. The BHV compactness, identifiability and quartet-separation application is in the paper. |
| Finite-net likelihood principle | `half_affinity_identity`, `half_affinity_bound`, `half_likelihood_moment_bound`, `net_escape`, `markov_exp_bound`, `finite_net_event_bound`, `mle_net_bound` | Literal product measures and Hellinger integrals. Net coverage, score Lipschitzness, likelihood normalization, integrability and information bounds are explicit premises. No fixed-topology estimator restriction. |
| `ε=1/k` substitution | `sample_net_substitution` | Exact algebra; BHV covering cardinality is derived in prose. |
| Two-point lower bound | `two_point_error_sum`, `two_point_error_one`, `active_locus_information`, `square_root_information_budget` | Actual probability measures and metric estimator events. Classical Pinsker, KL additivity and the pendant-edge construction are cited/application steps. |

The Challenge embeds the canonical `Defs.lean` verbatim and imports only Mathlib. Its 25 theorem signatures are generated directly from the proof source, with the two section-local inner-product binders made explicit. Solution repeats those same signatures and applies the corresponding proved declaration. Comparator is configured to compare all 25 targets and the 13 canonical definitions/abbreviations.

## Assumption review

The key lower-bound theorem does **not** assume a positive-volume separated cap. It constructs both Euclidean balls, proves their gap inequalities, proves equal positive volume, derives the pointwise density lower bound, and integrates it. The log normalizer is an arbitrary real number in this lower-bound theorem; no derivative, symmetry, homogeneous observation space, or normalizer cancellation is presumed.

The measurable chart hypothesis `map chart (volume.restrict patch) ≤ μ` says the observation measure contains the coordinate volume. The two distance identities say both nearby parameters and the observation patch are in one Euclidean orthant. These are exactly the BHV background facts used in the paper. They are not assertions of the desired information conclusion.

The global theorem separates these issues explicitly: local restricted truths are interior; the observation measure has full support on its space; the finite family of masks has fixed positive scales; compactness supplies a positive information gap away from truth; one quartet is selected for each candidate; restriction Lipschitzness transfers that quartet gap to each locus that contains it. It makes no assumption that a larger-leaf observation restricted to a quartet has the quartet-model law.

## Reviews and checks performed

1. Mathematical self-review and an independent agent review of the cap, normalization, coverage, finite-net and lower-bound arguments.
2. Source inspection against Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including real inner-product identities, Haar ball volume, set-integral monotonicity, map integrals, finite product integration, Markov and finite union bounds.
3. Exact rational squared-norm checks plus 80-digit Decimal checks of the nonlinear inequalities, genuine continuous three-ray models, exact finite MLE event calculations, and product-affinity identities. See `checks/verification.json`.
4. Text-level canonical-definition equality, theorem-signature generation consistency, proof-placeholder/custom-axiom scan, and official metadata-schema validation. See `checks/static-audit.json`.
5. PDF rendering and page inspection; archive payload hash verification.

None of these steps is Lean elaboration or kernel checking. The static axiom scan only rules out custom source declarations; the actual dependency axioms of each theorem have not been evaluated. `lean/scripts/Audit.lean` is supplied for that later step.
