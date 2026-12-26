# Review record

## Mathematical review

The development distinguishes five points that can otherwise produce false conclusions:

1. Densities are taken relative to a specified maximal-chamber volume. A continuous representative across lower-dimensional faces is stronger than an almost-everywhere interior formula.
2. Full-dimensional cumulative coordinates have determinant one. An exactly fixed root uses an intrinsic Hausdorff slice with factor sqrt(n−1); normalized laws absorb this one global constant.
3. Uniform-weight rigidity requires a nonzero common-star trace and topology/time factorization. It does not forbid nonuniform topology marginals in a dependent model.
4. Repair densities have exact chamber masses. Their baseline is positive only when every requested topology weight is positive; zero weights use baseline zero.
5. The distance obstruction uses only two scalar density values. It does not preclude a metric using an entire distribution or other information.

The explicit birth–death kernel is used only for positive fixed origin and supercritical/pure-birth parameters shown in the paper. Other models require a separate continuous-kernel verification. The general analytic lemma itself permits every continuous kernel. Gamma/exponential normalization and the biological density identifications are documented background outside the formal target list.

The coordinating agent independently reviewed the paper and confirmed the core determinant, common-star, mixture-mass, TV, fixed-root-volume and metric arguments. The resulting face-measure clarification was incorporated.

## Lean source review

All targets have complete source proofs. The main topology theorem constructs the continuous quotient lift; continuity is not assumed as the desired conclusion. The matrix theorem proves the actual volume pushforward with Mathlib's determinant change-of-variables result. Normalization is proved by integral linearity from explicit unit-integral assumptions for the input component densities. The sampler realizes this exact mixture using standard normalized exponential/gamma components.

Pinned/current Mathlib primary source APIs were inspected for quotient lifts/maps, determinant of lower-triangular matrices, determinant interchange, matrix-to-linear equivalences, volume pushforward, continuous finite sums/products, product inequalities, and nonzero cancellation. Renamed finite-product/sum continuity identifiers were corrected during source review.

No Lean build or elaboration was run. Source review cannot certify that all scripts elaborate. No kernel, NanoDa or Comparator success is claimed.

## Independent checks

`checks/results.json` records the final exact and finite checks. These independently enumerate ranked merge histories, group degenerate time coordinates by surviving lineage partitions, and verify trace consistency. Algebra and matrix checks use rational arithmetic. Sampler smoke tests check output support and explicit zero-weight handling; no Monte Carlo frequency estimate is treated as proof.

Challenge/Solution signatures and full standalone replay are identical to the canonical source after namespace substitution. The official metadata schema was validated. Archive membership and content hashes were checked. All six PDF pages were rendered and visually inspected.
