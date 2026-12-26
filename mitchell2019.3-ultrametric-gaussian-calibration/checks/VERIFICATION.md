# Verification record

## Executed

- 3,375 exact rational constrained Gaussian profile minima agree with the minimum standardized-gap statistic.
- 3,375 exact common-height shifts and 162 coordinate permutations preserve the statistic.
- 1,500 exact threshold-event partitions and 176 constrained-square minimizations pass.
- 39 rational normal-CDF enclosures contain independent 100-digit reference values.
- Supplementary numerical checks: 60 bivariate-tail quadratures lie within the monotone Riemann bounds; 180 null-tail cases obey the stated sharp Gaussian envelope.
- Official metadata schema v0.4 validation passed.
- `docs/paper.pdf` built as five pages; all five pages were visually inspected by the coordinating agent, with no clipping or broken layout found.

Results are reproducible with `python checks/verify.py` and are recorded in `verification-results.json`.

## Source review

The author checked the real inner-product API and finite real-measure API against the pinned Mathlib sources. The coordinating agent independently checked the Gaussian cell argument, exact profile formula, confidence-set coverage, total-variation grid correction, and rational normal-enclosure logic. A separate question agent found no substantive mathematical blocker in the core proof or calculator; input-validation issues were corrected.

No new mathematical assertion is justified only by finite numerical agreement. The unrestricted proofs are in the manuscript; the implementation checks detect coding errors.

## Not executed or not claimed

- Lean elaboration, compilation, kernel verification, runtime axiom inspection.
- Palomar Comparator or NanoDa execution.
- External human review or a proof of exhaustive novelty.
- External Palomar submission or acceptance.

The 25-target source correspondence includes explicit Gaussian-background boundaries. The finite-measure transfer does not assume the full desired uniform Gaussian bound. Classical one-cell isoperimetry and Gaussian distribution facts are identified as external inputs.

The adaptive prototype's quadrature and grid error bounds are mathematically valid in exact special-function arithmetic. SciPy roundoff is not enclosed; this output must not be described as a machine-certified p-value. The default uniform routine is separately certified by exact Fraction arithmetic and analytic series bounds.

## Independent coordinating check

`checks/independent_profile.py` compares the direct minimum-gap statistic with an independently implemented three-ray generalized-least-squares profile using 2,000 Gaussian-data/SPD-covariance cases. All 2,000 profile, common-height and coordinate-permutation checks passed; the maximum absolute profile discrepancy was below `6.5e-15`. These floating-point checks supplement the exact rational suite and do not replace the proof. The two coordinate implementations share no calculator code.

The coordinating static checker also validates all 25 Challenge/Solution signatures, rejects admissions in the library and Solution, and validates the official v0.4 metadata. Runtime axiom results are omitted from metadata because that audit was not executed; the intended permitted axioms remain in the Comparator configuration.
