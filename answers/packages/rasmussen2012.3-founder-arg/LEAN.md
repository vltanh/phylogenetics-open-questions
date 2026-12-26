# Formal scope

| Manuscript argument | Lean declaration |
| --- | --- |
| Finite carrier ancestry | `ancestry_mass_bound` and `ancestry_preserves_site_union` prove the mask mass inequality and site union invariant. `kingman_merger_rate` counts unordered pairs in a pool. `zero_crossover_full_masks` preserves full masks and decreases the carrier count by one. |
| Founder endpoint bridge | `positive_founder_path` bounds continuation below by a positive trace ending at the founder. `next_normalizes` and `conditional_trace_exact` give the normalized next-state law and the exact probability of a full endpoint trace, including traces with zero continuation. |
| Uniformization cutoff | `kernel_stochastic` normalizes the Poisson-routed slice kernel. `truncation_bound` controls full minus truncated terminal mass by the sum of the discarded Poisson tails and bounds the conditional loss ratio. |
| Two-site diagnostic | `two_site_generator_terms` verifies the generator coefficients for the founder and coalesced subset. `two_site_ratio_coefficient` derives the excess slope from those coefficients. |

The manuscript constructs the labelled continuous-time process and component gluing, proves almost-sure stopping in the constant-rate ancestral pool, and controls the series remainder for the small-time limit. It also proves the total variation interpretation of the conditional loss ratio. The executable checks compare labelled and aggregated event rates and independently calculate small-time coefficients on synthetic masks.

The standalone Comparator verifies the displayed statements. The Solution uses the standard axioms audited in `lean/scripts/Audit.lean`.
