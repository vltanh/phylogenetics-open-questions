# Status: Partial

Catalogue question: **tinnik.3**. The original question asks for the theoretical and practical limits of inferring internal blob structure in the presence of noise.

## Claimed result

The manuscript constructs arbitrary-level single-blob network pairs with balanced inheritance and positive edge lengths. It proves an exact rare-route testing barrier, the matching displayed-tree optimum, and a sharp exponential sample-complexity scale for one specified gene quartet.

## What remains open

There is no general practical-identifiability criterion or reconstruction algorithm for arbitrary blobs. The networks have the same tree of blobs; the result does not make that tree hard to recover. The stronger fixed-quartet lower bound is not asserted for all quartets jointly. A corresponding construction without reticulation stacks remains open.

These broader directions are parked, with the established theorem and limitations retained in the paper and research record.

## Verification status

The scoped result has handwritten proofs, independent exact checks, and source-reviewed Lean targets. Lean compilation, kernel replay, Comparator/NanoDa execution, Palomar acceptance, and human peer review remain pending. The continuous-process interpretation is documented in `COVERAGE.md`.

Here **Claimed** means a complete mathematical argument is supplied for the explicitly scoped theorem, subject to review. **Partial** means the original catalogue question is not completely answered. These labels do not assert kernel verification.
