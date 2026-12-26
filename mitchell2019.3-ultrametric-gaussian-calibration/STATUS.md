# Status: Partial

## Completed mathematical scope

- Exact Gaussian likelihood-ratio statistic for the relaxed three-point ultrametric mean locus, with arbitrary known positive-definite covariance.
- Exact finite-parameter law as three bivariate normal tails.
- Sharp uniform χ²₁ calibration, proved through a general finite convex-cell Gaussian bound.
- Optional confidence-envelope procedure with explicit finite nuisance-grid and monotone-quadrature bounds.
- Exact rational statistic and certified rational enclosure for the uniform p-value.

## Verification scope

The paper and the 25 Lean proof targets have been reviewed at source level. Exact regressions and supplementary numerical comparisons pass. The official v0.4 metadata schema validates. The five-page PDF has been built; final page review and package-integrity checks are recorded by the coordinating audit.

**Lean elaboration, compilation, kernel checking, runtime axiom inspection, Comparator and NanoDa have not run.** The source may still contain elaboration mistakes. Challenge placeholders are intentional; no placeholders occur in the implementation library or Solution.

The formal targets establish actual geometric/measure identities and calibration assembly. Classical Gaussian construction and distributional specializations, Borell isoperimetry, separating hyperplanes, normal CDF convexity, and the bounded-convergence specialization are explicitly outside the current Lean development. This is not a complete kernel formalization of all cited background.

## Open work

1. A uniform approximation theorem for a specified evolutionary-distance estimator, with a shrinking neighborhood of the star and covariance estimation included.
2. Exact or uniformly controlled inference when covariance is unknown.
3. The separate positivity boundary, bounded physical parameter spaces, and model-specific dependence among loci.
4. Validated special-function arithmetic for the optional adaptive prototype; its present numerical bounds do not include floating-point error.
5. Lean compilation, external specialist review, and formal import/verification of the analytic background.

No merge, external submission, original-author endorsement, or exhaustive novelty certification is claimed.
