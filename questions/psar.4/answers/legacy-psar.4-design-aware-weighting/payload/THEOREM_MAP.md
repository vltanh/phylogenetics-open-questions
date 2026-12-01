# Paper-to-Lean map

Every entry is a complete proof-source draft, not a kernel-verified result. The library namespace is `PsarWeights`; the standalone namespace is `PsarWeightsChallenge`.

| Paper statement | Declaration |
|---|---|
| Proposition 1: finite expectation identity | `score_expectation` |
| Theorem 2: complete fixed-weight characterization | `unbiased_iff` |
| Corollary 3: design-aware correction | `ht_unbiased` |
| Corollary 4: missing-support obstruction | `missing_support_impossible` |
| Lemma 5: removing one atom | `removed_atom_sum` |
| Theorem 6: independent-draw inclusion | `independent_inclusion` |
| Proposition 7: concrete distinct-mean bias | `distinct_three_bias` |
| Theorem 8: no universal support-only estimator for every n at least 3 | `no_universal_support_estimator` |
| Proposition 9: two-draw boundary | `two_draw_exact` |
| Proposition 10: double-weighting example | `posterior_double_weighting` |
| Proposition 11: range and ratio-bias example | `ht_range_and_ratio_bias` |
| Proposition 12: endpoint decomposition | `endpoint_decomposition` |
| Proposition 13: sharp pooling bounds | `pooled_bounds` |
| Proposition 14: endpoint conditional bounds | `endpoint_bounds` |
| Proposition 15: 100-context witness | `pooled_hundred_witness` |

Theorem 8 uses the internal lemmas `support_mean_step`, `support_mean_strict_step`, and `support_mean_strict_bias`. These reproduce the recurrence and induction in its paper proof. Solution replays their source; Challenge does not assume them.

Definitions cover arbitrary finite sample designs and independent finite draw vectors. The biological HMM, C++ sampler, and Python implementation are not imported as unproved assumptions into any theorem.
