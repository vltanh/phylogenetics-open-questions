# Paper and Lean statement map

The independent Challenge and Solution give the target signatures. The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

| Paper scope | Declaration in `BranchProfiles` and `BranchProfilesChallenge` |
|---|---|
| Lemma 1: original path records and prefix/suffix tables | `path_prefix_suffix_rejoin` |
| Lemma 1: original path records and prefix/suffix tables | `empirical_row` |
| Lemma 1: original path records and prefix/suffix tables | `empirical_total` |
| Lemma 1: original path records and prefix/suffix tables | `original_path_total` |
| Theorem 2: safe fusion and score separation | `fusion_exact_iff_minors` |
| Theorem 2: safe fusion and score separation | `score_separates_tables` |
| Theorem 3: exact deterministic splitting and minimum states | `normalized_row_sum` |
| Theorem 3: exact deterministic splitting and minimum states | `normalized_row_nonnegative` |
| Theorem 3: exact deterministic splitting and minimum states | `exact_split_iff` |
| Theorem 3: exact deterministic splitting and minimum states | `canonical_split_exact` |
| Theorem 3: exact deterministic splitting and minimum states | `minimum_deterministic_states` |
| Theorem 3: exact deterministic splitting and minimum states | `canonical_state_bound` |
| Theorem 3: exact deterministic splitting and minimum states | `finite_factor_card` |
| Theorem 3: exact deterministic splitting and minimum states | `tagged_canonical_exact` |
| Theorem 3: exact deterministic splitting and minimum states | `minimum_vertex_respecting_states` |
| Theorem 5: mixture normalization and null calibration | `mixture_nonnegative` |
| Theorem 5: mixture normalization and null calibration | `mixture_mass_bound` |
| Theorem 5: mixture normalization and null calibration | `likelihood_ratio_expectation` |
| Theorem 5: mixture normalization and null calibration | `calibrated_false_hit_bound` |
| Lemma 6: proper substitution/deletion observation channel | `mutation_outcome_total` |
| Lemma 6: proper substitution/deletion observation channel | `mutation_outcome_nonnegative` |
| Lemma 6: proper substitution/deletion observation channel | `mutation_histories_total` |
| Lemma 6: proper substitution/deletion observation channel | `mutation_histories_nonnegative` |
| Lemma 6: proper substitution/deletion observation channel | `observed_kernel_total` |
| Lemma 6: proper substitution/deletion observation channel | `observed_kernel_nonnegative` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `mem_bounded_words` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `finite_path_law_nonnegative` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `finite_path_law_supported` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `finite_path_law_total` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `language_mass_nonnegative` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `zero_language_mass` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `derivative_supported` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `normalized_supported` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `normalized_language_mass` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `canonical_generator_exact` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `canonical_generator_same_state` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `canonical_empirical_exact` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `normalized_derivative_congruence` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `canonical_transition_congruence` |
| Theorem 4: explicit variable-length canonical generator and derivative states | `normalized_law_derivative_congruence` |
| Theorem 7: equal diamond statistics and unsupported path mass | `flip_ne` |
| Theorem 7: equal diamond statistics and unsupported path mass | `paired_total` |
| Theorem 7: equal diamond statistics and unsupported path mass | `paired_at_self` |
| Theorem 7: equal diamond statistics and unsupported path mass | `paired_off_support` |
| Theorem 7: equal diamond statistics and unsupported path mass | `paired_nonnegative` |
| Theorem 7: equal diamond statistics and unsupported path mass | `all_local_marginals_half` |
| Theorem 7: equal diamond statistics and unsupported path mass | `same_diamond_edge_statistics` |
| Theorem 7: equal diamond statistics and unsupported path mass | `number_of_diamond_paths` |
| Theorem 7: equal diamond statistics and unsupported path mass | `local_model_normalized` |
| Theorem 7: equal diamond statistics and unsupported path mass | `retained_mass_exact` |
| Theorem 7: equal diamond statistics and unsupported path mass | `unsupported_mass_exact` |
| Theorem 7: equal diamond statistics and unsupported path mass | `unsupported_query_inflation` |
| Theorem 7: equal diamond statistics and unsupported path mass | `smoothed_total` |
| Theorem 7: equal diamond statistics and unsupported path mass | `smoothed_nonnegative` |

Runtime operation counts and the Python-to-Lean refinement are not formalized. The generator is explicit on variable-length `List` words and derives its law from the original finite records; the minimum-state result is restricted to deterministic assignments preserving original vertex tags.
