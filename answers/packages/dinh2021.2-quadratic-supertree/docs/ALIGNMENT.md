# Formal coverage

| Paper component | Source declarations | Exact boundary |
|---|---|---|
| Two fixed caps | `positive_cap_geometry`, `negative_cap_geometry`, `cap_volume`, `cap_volume_pos`, `cap_log_separation` | General real inner-product geometry and finite-dimensional Lebesgue volume. The cap gap and positive mass are proved. |
| Scalar information lemma | `hell_kernel_separated`, `hell_kernel_le_kl`, `kl_kernel_upper` | Literal exponential functions; no abstract information-separation assumption. |
| Identification with density divergences | `density_log_ratio`, `density_hellinger_identity`, `normalized_kl_identity` | Actual logarithms/square roots, with positivity, normalization and integrability stated. |
| Local quadratic information | `arbitrary_direction_patch_lower`, `local_coefficient_pos`, `hell_integral_le_kl`, `normalized_kl_upper`, `normalizer_bound`, `full_log_ratio_bound` | The chart's measurable volume inclusion and within-patch distance identities are structural inputs. The lower coefficient, direction choice, density mass and arbitrary-normalizer sign split are proved. |
| Globalization and quartet coverage | `globalize_quadratic`, `information_from_coverage` | Quantitative globalization and finite-sum arithmetic. The BHV compactness, identifiability and quartet-separation application is in the paper. |
| Finite-net likelihood principle | `half_affinity_identity`, `half_affinity_bound`, `half_likelihood_moment_bound`, `net_escape`, `markov_exp_bound`, `finite_net_event_bound`, `mle_net_bound` | Literal product measures and Hellinger integrals. Net coverage, score Lipschitzness, likelihood normalization, integrability and information bounds are explicit premises. No fixed-topology estimator restriction. |
| `ε=1/k` substitution | `sample_net_substitution` | Exact algebra; BHV covering cardinality is derived in prose. |
| Multiscale likelihood bound | `chain_budget`, `chain_escape`, `shell_union` | Deterministic threshold sum, finite probability union over data-dependent approximants and geometric shell allocation. |
| Two-point lower bound | `two_point_error_sum`, `two_point_error_one`, `active_locus_information`, `square_root_information_budget` | Actual probability measures and metric estimator events. Classical Pinsker, KL additivity and the pendant-edge construction are cited/application steps. |

Lean proves the cap geometry and information inequalities, the independent-product finite-net estimate, the finite chain and shell bounds under explicit increment and approximation hypotheses, and the testing inequalities. The restriction geometry, increment tail calculation, packing, fixed-face argument and statistical application are manuscript proofs.

The bound applies to independent loci with fixed mask-specific scales and the stated observation domains. The fixed-face extension uses full capped orthants. Constants can depend on the truth and taxon set. General error families and computational guarantees for finding a global maximizer remain outside the result.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The Challenge embeds the canonical definitions and imports Mathlib. The synchronization script checks its signatures and those in the Solution.
