# CharacterJoins Lean scope

| Manuscript component | Declarations in `CharacterJoinsChallenge` |
| --- | --- |
| Fitch boundary attachment and root merge | `one_edge_attached_minimum`, `fitch_merge_at_a_root` |
| Sharp excess boundary cost and observed-leaf witness | `sharp_boundary_margin`, `two_observed_leaves_force_the_boundary_score` |
| Split distance from the shared count | `reference_distance_from_shared_count` |
| Likelihood joining, normalization and monotone completion | `likelihood_join_homogeneity`, `normalization_aggregates_site_scales`, `same_profile_likelihood_is_monotone` |
| Distinct topology qualification under realization replacement, capped joins and bucket unions | `distinct_qualification_of_best_realizations`, `capped_buckets_preserve_distinct_join_ranks`, `capped_union_preserves_distinct_ranks` |
| Probability products and rank thresholds under score perturbation | `product_probability_perturbation`, `threshold_shift_of_score_bound` |

The manuscript gives the full chart induction and the row total-variation coupling on the continuous transition family. The Lean lemmas give exact local recurrences, retention and perturbation properties.

In `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](lean/palomar/CharacterJoins/comparator.json) lists the theorem entry points.
