# Verification record

## Mathematical checks

`checks/verify.py` checks canonical histories for duplicates and verifies the complete seven-by-seven coefficient tables. For alphabet sizes 2 through 6 it compares labelled histories with the falling-factorial multiplicities. Exact rational tests cover both degenerate endpoints, small alphabets, the sharp 122/123 boundary and larger alphabets.

Symbolic checks cover normalization, the exact cubic gap, both `H_122` square certificates, the concavity identity, the uniform witness and the large-alphabet bound.

`checks/independent_review.py` computes the laws of the child states directly for alphabets 2 through 8. This independent calculation reproduces the symbolic gap, cutoff certificates and rational witness.

The proof for arbitrary alphabet size uses the algebraic identities and inequalities in the manuscript.

## Source and package checks

- The implementation and independent Solution have no source `sorry`, `admit`,
  `native_decide`, added `axiom`, or `unsafe` declarations.
- The Challenge and Solution have matching target statements and definitions. The
  independent Solution replays the implementation source without importing it.
- The metadata validates against the official formalization.yaml v0.4 schema.
- Lean/Mathlib toolchain and manifest pins agree at v4.37.0-rc1.
- The manuscript builds with Tectonic.
- The deterministic archive has a complete file manifest and SHA-256 checksum;
  every archived source byte is checked against its local file.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The handwritten canonical-colouring interpretation and the analytic interpretation
of the quantitative large-alphabet estimate are stated in [COVERAGE.md](../COVERAGE.md).
