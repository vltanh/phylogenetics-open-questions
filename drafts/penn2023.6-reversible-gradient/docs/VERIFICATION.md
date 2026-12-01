# Verification record

**Claimed result. The pinned Lean build and local Comparator passed all 30 targets.**
Executable axiom inspection found only `propext`, `Quot.sound`, and `Classical.choice`.
Local Comparator used the default Lean kernel. NanoDa was unavailable locally.

## Mathematical and executable checks performed

- Independent dense forward differentiation: 110 exact-rational cases with n = 2,…,12,
  rooted and unrooted initialization, mixed-zero/one-hot/random rational rows,
  signed asymmetric costs, 330 arbitrary directions, and 60 coordinate partials.
- Every reverse intermediate matrix was compared exactly with the forward matrix at its
  stage. Both sweep counts matched `binomial(n,3)`, and row output counts matched
  `binomial(n,2) − 1`.
- Eighteen exact row-normalization checks and invalid-input checks were executed. The
  implementation rejects negative weights, incorrect row lengths, nonunit row sums,
  and nonfinite floating-point weights or costs.
- An independently written raw-graph checker explicitly builds the insertion trees and
  computes distances by breadth-first search. Its 42 cases through n = 8 enumerate
  35,478 literal trees and check 462 gradient entries modulo row constants. Both rooted
  and unrooted cases, zero and one-hot weights, and signed asymmetric costs are included.
- The parent research agent independently checked the local reverse equations, full
  reverse-induction scope, and the raw-graph implementation; the package author checked
  the complete Lean source and primary Mathlib API definitions at the pinned revision.
  A further independent agent reviewed the inverse, full gradient and scope, and caught a
  finite-sum division rewrite issue; the source was repaired against the pinned
  `Finset.sum_div` declaration before final packaging. The current revision compiled against
  the matching dependency lock.
- Static packaging checks compare canonical definitions and every public theorem signature
  between Challenge and Solution, replay the exact source assembly, scan the proof sources
  for holes or new axioms, validate v0.4 metadata against the vendored official schema,
  inspect the dependency pins, and verify the deterministic archive hashes.

The exact Python checks reproduced the committed receipts in `checks/`. The rebuilt PDF and
submission archive were verified separately. The arbitrary-size result is proved by induction
on insertions.

## Known limits

The float path is ordinary floating-point evaluation. The exact inverse denominator bound
applies to exact simplex inputs; the float validator accepts row-sum discrepancies of up to
1e-12. No bitwise inverse, error bound, runtime benchmark, or GPU memory measurement is
claimed. The arithmetic complexity is a scalar-operation count, not rational bit complexity.
