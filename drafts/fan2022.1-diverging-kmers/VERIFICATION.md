# Verification record

Mathematical status: **Claimed**. Lean status: **source-reviewed, uncompiled draft**.
No external submission, acceptance, human peer review or kernel certificate is claimed.

## Mathematical review

The coordinating agent and separate agents checked the endpoint correction,
overlapping-boundary count, four-edge classification, covariance aggregation,
actual finite product-law moments, decoder equality and simultaneous event bound.
The bound counts each leaf's boundary event once and never conditions the iid
moment calculation on decoding success. Independent reviews also checked the
arbitrary-divergence limit and the scope of the fixed-k necessity argument.

The source files use the pinned Mathlib APIs inspected in the Mathlib checkout.
Review found and corrected sum-rewrite and expectation-linearity source issues.
This is a source review, not a claim that the remaining code elaborates.

## Reproducible exact checks

`python checks/verify.py` produces `checks/results.json`:

| Check | Coverage |
| --- | ---: |
| Binary word and admissible k cases through length 11 | 36,868 |
| Balanced spectra among those cases | 4,072 |
| Corrected lag entries compared with the original-word statistic | 131,964 |
| Exact rational covariance cases | 750 |
| Four-edge classifications | 56,875 |

The covariance checker enumerates moments by symmetric difference of actual
edge endpoints. It does not call the estimator or infer a proof from simulated
floating-point data. Its supplemental closed-form checks are not separate
claims of formalized theorems.

Separate review computations additionally checked 131,220 distinct-lag endpoint
tuples and 15 complete iid pair-law enumerations at rational correlations,
confirming normalization, the mean, the exact MSE identity and its bound. These
are supporting review observations; the reproducible primary check file and
saved counts above are the repository's test record.

## Statement and package checks

`python lean/scripts/check_alignment.py` compares the full core definitions,
23 additional exact definition/law-construction blocks, and 15 public target
signatures. It confirms that the independent Challenge imports only Mathlib,
that Solution does not import Challenge, and that proof source has no holes or
extra axioms. Only the Challenge's 15 intentional target placeholders remain.

`python checks/validate_package.py` validates metadata against the vendored
official v0.4 schema, dependency pins and required package files, and runs that
alignment check. Its results are saved in `checks/package-validation.json`.

`python checks/package.py` rebuilds the complete deterministic archive, writes
its SHA-256 and per-file manifest, then reads every archived member back and
checks its content hash. The manuscript PDF and its source are both included.
All final PDF pages were rendered and visually inspected.

## Deliberately unrun

- Lean elaboration and compilation.
- Compiled theorem dependency/axiom audit.
- Lean kernel replay, Comparator and NanoDa.
- Human review or external Palomar submission.

The future audit script prints the axiom dependencies of every public proof
declaration and every Solution target; the Comparator configuration separately
permits only Lean's standard classical foundations. Their sources are included,
but execution has not been claimed. The independent Challenge
contains target holes by design; it is not a proof artifact to be trusted.
