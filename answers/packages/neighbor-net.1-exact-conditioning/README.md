# Exact conditioning and certified split weights for NeighborNet

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The stability theorem requires KKT fits for both data vectors. The certificate targets distinguish a feasible proposal from a verified optimum, with the inverse energy controlling coefficient error. This analyzes a fixed full circular order and offers certification and screening for a supplied fit. It does not guarantee a faster optimizer on every instance.

**Partial answer.**

Question [`neighbor-net.1`](research/question.json), posed by Bryant and Moulton in 2004,
asks for more efficient nonnegative least-squares split weighting. Published work already
improved that step. This package credits those advances and addresses the exact conditioning
question explicitly left in Bryant–Huson (2023), together with exact accuracy certificates.

## Result

For the full circular-split design matrix `A` on `n >= 2` taxa, let
`C` have rows `e_i - e_(i+1)` and final row `e_(n-1) + e_0`.
Then `A⁻¹ = (1/2) compound₂(C)`. An explicit antiperiodic Fourier basis gives every singular value.

The exact Euclidean condition number is

- **Even n:** `2 / (1 - cos(pi/n)) - 1`.
- **Odd n:** `2 / (1 - cos(pi/n)) - 2`.

The inverse norm is `1 + cos(pi/n)` for even `n`, and `2 cos(pi/n)` for odd `n`.
It is always below two. The large relative condition number therefore does not mean that
absolute distance errors must be amplified by a quadratic factor.

For any nonnegative candidate weights, a rational certificate computed in `O(n²)` arithmetic
operations bounds the objective gap, fitted-distance error and coefficient error. It also
certifies individual splits to have zero weight at the exact optimizer. The implementation
uses four sparse inverse updates and prefix sums. It never constructs the dense design matrix.

This is an exact conditioning and certification result, **not a new faster general NNLS optimizer**.
The circular order is fixed. No claim about historical reticulation or statistical significance
is made.

## Files

- [Paper PDF](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Paper–Lean correspondence](docs/paper-lean-map.md) and [independent source review](docs/source-review.md).
- [Lean project](lean/) with independent [Challenge](lean/palomar/NeighborConditioning/Challenge.lean)
  and [Solution](lean/palomar/NeighborConditioning/Solution.lean).
- [Exact certificate implementation](checks/weighting.py), [independent checks](checks/verify.py),
  and [verification record](VERIFICATION.md).
- [Prior-work and selection audit](research/selection.md), [status](STATUS.md),
  and [submission instructions](SUBMISSION.md).
- [Stopped sparse-dual optimizer route](research/neighbor-dual-stopping.md), with
  exact finite checks, benchmark source and preserved unsuccessful cases.
- [Palomar archive](palomar-submission.zip), [source manifest](SOURCE_MANIFEST.json),
  and [archive checksum](palomar-submission.sha256).

## Prior work and repository history

The four-point inverse and quadratic-time products are classical and explicitly credited.
Bryant–Huson (2023) already improved numerical optimization; fast-nnt (2026) reports further
implementation advances. No novelty is claimed for these existing algorithms or for generic
NNLS duality.

## Verification

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/validate_package.py
python checks/package.py
```

Exact tests cover matrix inversion, fast products, singular values, active-set optimizers, certificates and safe screening.

## Credits and license

Apache-2.0. See [LICENSE](LICENSE).
