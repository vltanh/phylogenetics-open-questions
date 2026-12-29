# Correspondence with the paper

Lean proves the finite overlapping profile expansion, Hamming-ball weights, population inverse bounds, recovery of the projected score, radius-one eligibility, covariance and tail bounds, and convergence in probability of the clipped correlation estimate. The paper gives the logarithmic distance interpretation, interval construction and integer convolution algorithm.

The table in [the paper](paper.pdf) gives the mathematical statements and declarations. The [target list](../lean/palomar/KernelCalibration/targets.json) specifies the arguments for the Solution wrappers.

In Theorem 7.1, `lagWord` uses index `a` for separation `a+1`. The proof of `lag_coincidence` reads the low bit to locate the starts and the high bit to locate the ends. This admits overlapping windows. The diagonal bound counts the possible intersections with each other separation. `estimator_consistent` quantifies over sequences of lengths, word lengths and radii preserving the degree-two eigenvalue. The limit concerns risk under each finite joint distribution.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/KernelCalibration/comparator.json
```
