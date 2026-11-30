# Paper–Lean correspondence

All listed signatures are identical in the independent Challenge and standalone Solution. Proof sources are uncompiled. The package does not equate the full mathematical algorithm with its partially formalized certificate core.

| Declaration | Module | Exact scope |
| --- | --- | --- |
| `clip_left` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `clip_middle` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `clip_right` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `clip_degenerate` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `quadratic_nonneg` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `quadratic_scaled` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `cone_scaled` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `quadratic_expansion` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `scatter_nonneg` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `mean_rows` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `scatter_rows` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `contrast_rows` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `left_row_exact` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `middle_row_exact` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `right_row_exact` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `gate_coordinate` | `Algebra` | Scalar clipping/moments, equation (3); gate coordinate identity (7). The abstract metric-space projection theorem is separate. |
| `stationarity_of_coordinates` | `Certificates` | Propositions 3–4: normalization, recovery and KKT certificate soundness. Attainment/necessity are classical paper dependencies. |
| `certificate_minimizes` | `Certificates` | Propositions 3–4: normalization, recovery and KKT certificate soundness. Attainment/necessity are classical paper dependencies. |
| `cell_scale_positive` | `Certificates` | Propositions 3–4: normalization, recovery and KKT certificate soundness. Attainment/necessity are classical paper dependencies. |
| `recover_cell` | `Certificates` | Propositions 3–4: normalization, recovery and KKT certificate soundness. Attainment/necessity are classical paper dependencies. |
| `normalized_ratio_bound` | `Certificates` | Propositions 3–4: normalization, recovery and KKT certificate soundness. Attainment/necessity are classical paper dependencies. |
| `perfect_separation_of_normalized_zero` | `Certificates` | Propositions 3–4: normalization, recovery and KKT certificate soundness. Attainment/necessity are classical paper dependencies. |
| `residual_bound` | `Bounds` | Lemma 5 and Theorem 6: sharp finite-sample residual and overlap inequalities; repeated-point moment identity. |
| `centered_sum` | `Bounds` | Lemma 5 and Theorem 6: sharp finite-sample residual and overlap inequalities; repeated-point moment identity. |
| `witness_scatter_bound` | `Bounds` | Lemma 5 and Theorem 6: sharp finite-sample residual and overlap inequalities; repeated-point moment identity. |
| `combine_scatter_bounds` | `Bounds` | Lemma 5 and Theorem 6: sharp finite-sample residual and overlap inequalities; repeated-point moment identity. |
| `overlap_bound` | `Bounds` | Lemma 5 and Theorem 6: sharp finite-sample residual and overlap inequalities; repeated-point moment identity. |
| `overlap_bound_lt_two` | `Bounds` | Lemma 5 and Theorem 6: sharp finite-sample residual and overlap inequalities; repeated-point moment identity. |
| `sharp_moment_identity` | `Bounds` | Lemma 5 and Theorem 6: sharp finite-sample residual and overlap inequalities; repeated-point moment identity. |
| `scatter_zero_iff` | `Degeneracy` | Section 4 scalar zero-scatter, separating-cut and overlap obstructions. Real-tree hull equivalence remains a geometric argument. |
| `perfect_iff_constants` | `Degeneracy` | Section 4 scalar zero-scatter, separating-cut and overlap obstructions. Real-tree hull equivalence remains a geometric argument. |
| `separating_cut` | `Degeneracy` | Section 4 scalar zero-scatter, separating-cut and overlap obstructions. Real-tree hull equivalence remains a geometric argument. |
| `overlap_forbids_perfect` | `Degeneracy` | Section 4 scalar zero-scatter, separating-cut and overlap obstructions. Real-tree hull equivalence remains a geometric argument. |
| `regime_coverage` | `Reduction` | Actual regime coverage and sample-to-quadratic/certificate correspondence in Section 2. |
| `regime_exact` | `Reduction` | Actual regime coverage and sample-to-quadratic/certificate correspondence in Section 2. |
| `combined_quadratic` | `Reduction` | Actual regime coverage and sample-to-quadratic/certificate correspondence in Section 2. |
| `clipped_sample_certificate` | `Reduction` | Actual regime coverage and sample-to-quadratic/certificate correspondence in Section 2. |
| `fixture_moments` | `Fixture` | Section 5 exact fixture moments and all observed-coordinate endpoint comparisons. |
| `fixture_observed_endpoints` | `Fixture` | Section 5 exact fixture moments and all observed-coordinate endpoint comparisons. |
| `finite_cover_certificate` | `GlobalCertificate` | Section 6 finite-family certificate transfer. The explicit covering contract is constructed in the paper, not yet by Lean. |

## Explicit boundaries

The scalar and certificate statements use actual finite observations. The full real-tree carrier-cover theorem, CAT(0) nested-projection argument, QP attainment and KKT necessity, rational-solution existence, bit-complexity analysis, divergent-score limit, sorted cell-cover construction and Python refinement are mathematical arguments or cited dependencies in the paper; they are not hidden Lean axioms and are not claimed formalized. `finite_cover_certificate` takes a finite covering contract and genuine local certificates, then proves the global score bound. It does not assume a global minimizing conclusion.
