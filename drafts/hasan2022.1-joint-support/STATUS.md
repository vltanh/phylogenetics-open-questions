# Status: Partial

## Established in this draft

- Explicit local covariance factors for arbitrary finite categorical tree kernels.
- Literal finite-source extension and induction proving the complete factor.
- Real score projection and finite mixtures, including category-specific trees.
- A streaming O(sum_c r² N_c + C r m) arithmetic sampler without a dense covariance
  matrix; the second term is absorbed for distinct reference vertices.
- Exact finite-product distinction between per-site classes and a class held fixed
  across the entire alignment; the between-class term has different scaling.
- Classical finite-state JC covariance recovered and credited; a two-rate example
  demonstrates a nonzero between-class covariance on unshared paths.
- Executable input validation, exact rational source comparisons, and streaming
  basis-noise checks.

## Remaining

- Compile/elaborate Lean and run its kernel, axiom audit, Comparator and NanoDa.
- Independently review priority and suitability; no novelty certification.
- Fit query placement, edge models and mixture probabilities from observations.
- Validate placement support empirically against APPLES nonparametric bootstrap.
- Unequal/biased site masks, uncertain alignments, continuous mixtures, lineage
  discordance beyond a supplied finite category list, and general estimator bias.
- Finite-sample support coverage or decision-boundary guarantees.

The covariance is exact for the stated finite score law; Gaussian distributional
approximation and linearized corrected distances are not exact finite-sample laws.
The mathematical step has a defensible partial endpoint. Further progress should
focus on model fitting and measured calibration rather than relabeling the
classical covariance identities as new results.
