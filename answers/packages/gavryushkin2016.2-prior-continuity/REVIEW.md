# Review record

## Mathematical review

The conclusions depend on the following distinctions.

1. Densities are taken relative to a specified maximal-chamber volume. A continuous representative across lower-dimensional faces is stronger than an almost-everywhere interior formula.
2. Full-dimensional cumulative coordinates have determinant one. An exactly fixed root uses an intrinsic Hausdorff slice with factor sqrt(n−1); normalized laws absorb this one global constant.
3. Uniform-weight rigidity requires a nonzero common-star trace and topology/time factorization. It does not forbid nonuniform topology marginals in a dependent model.
4. Repair densities have exact chamber masses. Their baseline is positive only when every requested topology weight is positive; zero weights use baseline zero.
5. The distance obstruction uses only two scalar density values. It does not preclude a metric using an entire distribution or other information.

The explicit birth–death kernel is used only for positive fixed origin and supercritical/pure-birth parameters shown in the paper. Other models require a separate continuous-kernel verification. The general analytic lemma itself permits every continuous kernel. Gamma/exponential normalization and the biological density identifications are documented background outside the formal target list.

The review covers the determinant, common-star trace, mixture masses, total variation, fixed-root volume and metric obstruction.

## Lean verification

The main topology theorem constructs the continuous quotient lift from the trace compatibility hypothesis. The matrix theorem proves the actual volume pushforward with Mathlib's determinant change-of-variables result. Normalization is proved by integral linearity from explicit unit-integral assumptions for the input component densities. The sampler realizes this exact mixture using standard normalized exponential/gamma components.

The proof uses Mathlib’s quotient lifts, matrix equivalences, triangular determinants, change of variables, finite sums and products, and cancellation under a nonzero trace.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Independent checks

`checks/results.json` records the exact and finite checks. These independently enumerate ranked merge histories, group degenerate time coordinates by surviving lineage partitions, and verify trace consistency. Algebra and matrix checks use rational arithmetic. Sampler smoke tests check output support and explicit zero-weight handling.

The Challenge and Solution have identical target signatures. The standalone Solution matches the canonical library up to namespace substitution. The metadata passes schema validation.
