# Lean scope

[Conditional](lean/PartitionRates/Conditional.lean) proves that conditioning independent common-law columns on pooled counts makes the allocation law uniform. It proves the finite predictive-mixture version and strict rate monotonicity of the supplied spectral mismatch expression.

[Calibration](lean/PartitionRates/Calibration.lean) proves exact randomized level, conservative full-tail level and local score optimality among tests of the same size. [RateScore](lean/PartitionRates/RateScore.lean) derives the finite-prior conditional log derivative from the differentiable per-site probabilities.

The manuscript gives the table factorial formula, permutation variance, CTMC spectral representation, mismatch concentration and consistency, and the derivative for general priors under integrability and differentiation hypotheses.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`. The [Comparator configuration](lean/palomar/PartitionRates/comparator.json) specifies the publication declarations and kernels.
