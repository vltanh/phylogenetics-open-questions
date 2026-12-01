# Verification record

Status: **source-reviewed, uncompiled**. This record does not claim Lean acceptance.

## Mathematical review

The development uses the actual finite independent product law and actual uniformly selected labelled subsets. The reviewer checked the distinction between covariance across original iid samples and conditional variance of a fixed sample's subsets. The disjoint-pair numerator counts every ordered pair exactly once. General cut overlap is retained; no edge independence is assumed. The positive two-tip witness avoids reliance on zero-length edges.

The coordinating agent independently reviewed the model, the count formula, the unbiasedness subtraction, and the polynomial degree obstruction. The writing agent reviewed the proof source line by line and compared fragile API names against pinned Mathlib source. Detected and corrected issues included the product-indicator lemma name, rewriting partially applied functions by function extensionality, and an intersection-order convention in `Finset.card_sdiff`.

## Exact executable checks

`python3 checks/verify.py` passed:

- 4,326 count-table evaluations versus direct enumeration of ordered disjoint subsets, covering every four-cell count configuration through `n=6`, including empty depths.
- 1,596 nested-cut shortcut comparisons.
- 4,776 actual mean-PD subset calculations.
- 193 unconditional covariance comparisons obtained by enumerating **all original iid sample words** with exact rational probabilities, then independently averaging over their subsets. Positive two-tip, three-tip nonclock, and nonlaminar coverage cases are included.
- One exact negative variance-estimate witness (-5/12).
- 35 high-order finite-difference checks for the positive two-tip obstruction when `n<m+k`.

The last checks support a symbolic theorem; they are not a proof for arbitrary sample sizes. The Python implementation uses exact integer and `Fraction` arithmetic, not floating-point rounding.

## Source and packaging checks

The 17 target statement headers are copied exactly from the library into Challenge and Solution. The independent Challenge imports Mathlib only and copies all 19 shared definitions in the same namespace. Comparator explicitly lists all 19 definition names, and the source check enforces exact agreement with the shared-definition block. The library/Solution have no intentional proof holes or custom axioms. Dependency pins follow the reference layout. Metadata is validated against the official v0.4 schema; the final archive is reproducible and includes a SHA-256 file manifest.

PDF pages were rendered and inspected after the last layout correction.

## Not performed

No Lean build, elaboration, kernel checking, execution of the supplied axiom audit, Comparator/NanoDa run, human peer review, or Palomar submission has been performed. The source may still require elaboration repairs. Formal theorem/API review is not equivalent to compilation. The remaining commands are in the README.
