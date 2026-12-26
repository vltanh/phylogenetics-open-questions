# Verification record

## Executed

- 1,620 exact rational ray-projection comparisons, including negative projections and attained minima.
- 45 exact rational half-angle and Voronoi-cell identities.
- Seven signed rational exponential-sample/Vandermonde recoveries.
- 72 deterministic comparisons of the density against finite differences of an independently integrated radial-tail formula; largest difference below `1e-7`.
- 32 checks of the central closed formula; largest difference below `5e-16`.
- 24 density-plus-atom normalization checks, ten classical special cases, 48 equal-spacing tail comparisons, five noncongruent law-equivalence examples, six Mahalanobis nearest-ray comparisons.
- `lean/scripts/sync_targets.py --check`: canonical definitions copied byte-for-byte and 18 target signatures literally synchronized.
- Official formalization.yaml v0.4 metadata schema validation.
- Source-level mathematical and API review, using the pinned Mathlib source.

The output is in `results.json`. Numerical checks are ordinary floating-point regression checks and are not formal proofs, exhaustive tests or certified quadrature bounds.

## Not executed

Lean elaboration/compilation, kernel verification, runtime axiom audit, Comparator, NanoDa, external Palomar submission and independent human specialist review have not run. No claim of kernel acceptance is made. The library and Solution have complete proof-source drafts with no project axioms or placeholders; Challenge contains intentional theorem holes.

## Exact paper/formal boundary

The proof source covers real-vector ray minima, geometric half-angle certificates, actual Gaussian rejection-mass polar integration, the polar Gaussian factor, interval-integral density differentiation, and the full normal-tail-profile uniqueness and finite certificate. The global angular partition and complete probability-law assembly are not formalized. Neither the main density nor the inverse gap theorem is inserted as a custom axiom or assumption equivalent to the desired result. Mathematical-only bridges are listed in paper Section 5.

PDF visual review is recorded below; the deterministic archive builder verifies every archived payload byte against its source.

## Coordinating review

The coordinating agent independently checked the gap-density constants, inverse characterization and finite certificate; a separate question agent cross-reviewed the analytic and Lean API arguments. No mathematical blocker was found. All six final PDF pages were visually inspected, and the final TeX build had no undefined references or overfull boxes. All-page text bounds were also checked for clipping. The final archive builder checks every archived payload byte against its source; none of these checks executes Lean.
