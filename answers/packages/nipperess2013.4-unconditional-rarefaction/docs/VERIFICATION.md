# Verification record

## Mathematical review

The development uses the actual finite independent product law and actual uniformly selected labelled subsets. The reviewer checked the distinction between covariance across original iid samples and conditional variance of a fixed sample's subsets. The disjoint-pair numerator counts every ordered pair exactly once. General cut overlap is retained; no edge independence is assumed. The positive two-tip witness avoids reliance on zero-length edges.

  Detected and corrected issues included the product-indicator lemma name, rewriting partially applied functions by function extensionality, and an intersection-order convention in `Finset.card_sdiff`.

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

The independent Challenge imports Mathlib and copies the shared definitions. Comparator lists those definitions explicitly. The source checker compares their statements with the library.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
