# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean treats finite rational probabilities. Given equal slot marginals and a fixed label histogram, exchangeable_labels derives the conditional test-label law. Theorems rank_identity, rank_coverage and exchangeable_coverage prove the resulting miss bound. The library treats fitted risk, posterior calibration, histogram factorization and the strict example. The paper explains the symmetry under conditioning, the multinomial counting factor and the interpretation of sequence summaries. The executable is tested separately. The theoretical method starts at the per-reference summaries on a fixed tree. It uses exchangeable labelled queries with fixed bins and offsets or a supplied joint model. Rank coverage is conditional on the group, with no guarantee for fixed training data or a fixed true edge. Biological performance and integration with a sequence collector remain untested.

## Argument

Summing indicators over the conditioned slots identifies the label marginal. Removing a test label shifts its threshold by one, so the rank comparison counts every tie. Summing absolute joint-mass discrepancies bounds fitted errors. The model calculation groups independent trials by retained counts and mismatch totals, then enumerates pushforwards for counts, rates and their combination.

## Correspondence

* Section 1 uses `smoothing_normalized`, `exchangeable_labels`, `rank_identity`, `rank_coverage` and `exchangeable_coverage`. The slot symmetry hypothesis concerns the law conditional on the keys and the histogram. `rule_excess` bounds the loss in joint success, `smoothing_error` works within a key, and `set_coverage_error` compares selected joint masses.
* Section 2 uses `decision_fibre` separately on the fibres, `posterior_fibre_calibration` on a constant posterior, and `credible_coverage` summed over the evidence. `prefix_minimal` bounds the mass of every shorter set by the threshold expression.
* Section 3 uses `histogram_factorization` for the ordered product and `witness_counts`, `witness_rates` and `witness_combined` for the pushforwards. The rate codes stand for no hit, zero mismatches, all mismatches and half mismatches, respectively.
* Section 4 uses `selected_zero_ambiguity` and `identity_categories_distinguish`.
