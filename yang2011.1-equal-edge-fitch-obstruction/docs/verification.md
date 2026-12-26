# Verification record

## Mathematical checks actually run

`checks/verify.py` passed:

- 877 generated canonical histories, with no duplicates.
- Both full seven-by-seven coefficient tables (98 cells).
- 67,170 labelled histories for alphabet sizes 2 through 6; every equality-pattern
  multiplicity agrees with the falling-factorial expression.
- 78 exact rational channel cases including both degenerate endpoints, small
  alphabets, the sharp 122/123 boundary, and larger alphabets.
- Symbolic normalization, exact cubic gap, both H_122 square certificates,
  concavity/interpolation identity, uniform witness, and large-alphabet bound.

`checks/independent_review.py`, written independently by the coordinating agent,
passed 42 labelled child-state cases for alphabets 2 through 8, with a distinct
set-law calculation and the same symbolic gap, cutoff certificates, and rational
witness. The reviewer also inspected the paper, probability representation,
and threshold argument and found no remaining mathematical blocker in scope.

These checks are supplemental finite calculations; the universal cutoff proof
uses the displayed algebraic identities and inequalities.

## Source / packaging checks actually run

- The implementation and independent Solution have no source `sorry`, `admit`,
  `native_decide`, added `axiom`, or `unsafe` declarations.
- The 22 Challenge/Solution targets and copied definitions match exactly; the
  independent Solution replays the implementation source without importing it.
- The metadata validates against the official formalization.yaml v0.4 schema.
- Lean/Mathlib toolchain and manifest pins agree at v4.37.0-rc1.
- The manuscript compiles to five PDF pages with no TeX overfull/underfull warning.
- The deterministic archive has a complete file manifest and SHA-256 checksum;
  every archived source byte is checked against its local file.

Source review checked relevant finite-sum, cast, and inequality API names against
available Mathlib sources. Compilation may still expose elaboration/tactic issues.

## Not performed

Lean compilation, kernel verification, executed axiom-dependency audit, Comparator,
NanoDa, external Palomar submission, acceptance, and human peer review were not
performed. PDF visual review is reported by the coordinating agent at integration.
The handwritten canonical-colouring interpretation and the analytic interpretation
of the quantitative large-alphabet estimate are stated in COVERAGE.md.
