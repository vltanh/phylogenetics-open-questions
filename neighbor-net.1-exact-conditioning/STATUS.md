# Status

**Partial** for the broad 2004 efficiency request `neighbor-net.1`.
**Claimed** for the exact all-order spectral and conditioning theorem stated in the paper.

Established in the mathematical draft:

1. The literal circular split matrix has inverse one half of the second compound of a signed cyclic difference matrix.
2. An explicit complete unitary diagonalization gives every singular value, including multiplicities.
3. Exact even/odd formulas determine the smallest and largest singular values and the Euclidean condition number.
4. Generic NNLS gap, fitted-error and screening certificates apply to the concrete real matrix through a proved real/complex bridge.
5. A rational `O(n²)`-arithmetic certificate checks a supplied nonnegative candidate and identifies provably zero optimizer coordinates.
6. Fixed-order NNLS coefficient estimates are Lipschitz with constant at most the exact inverse norm, which is below two.

Not established here:

- A faster general NNLS optimization algorithm, practical speed improvement over current implementations, or improved iteration complexity.
- Selection of an optimal circular order or identifiability of a historical network.
- Kernel-verified Lean correctness, successful Comparator/NanoDa execution, publication priority or peer review.

The original algorithmic request has published progress (2023 and 2026). The exact-conditioning
gap is explicitly documented in the 2023 source. Prior repository screening is disclosed.
The broader optimization track is parked after this concrete spectral/certificate result;
no unsupported runtime improvement is substituted for the original goal.
