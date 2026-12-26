# Exact conditioning and certified split weights for NeighborNet

**Catalogue status: Partial. Exact spectral result: Claimed. Lean: source-reviewed, uncompiled.**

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
uses four sparse inverse updates and prefix sums; it never constructs the dense design matrix.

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

The historical `NETWORK_ESTIMATION_ROUND3.md` at commit `77934367` had **screened and set aside**
`neighbor-net.1` after finding the 2023 work. It gave no spectral proof attempt. We disclose
that screening rather than describing the question identifier as wholly untouched.
The current contribution concerns the remaining analytical gap. Specialist novelty review
is still pending.

## Verification

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/validate_package.py
python checks/package.py
```

The independent checks cover 104,176 exact inverse-matrix entries, 225 fast-product comparisons,
680 numerical singular-value comparisons, 36 exact small NNLS optimizations, 144 candidate
certificates and 32 safe-screen decisions. The finite checks are corroboration, not the all-order proof.

The Lean toolchain and Mathlib are pinned to `v4.37.0-rc1`. Source comparison, admission scans,
mathematical review and API inspection were performed. **No Lean compilation, kernel replay,
executed axiom audit, Comparator or NanoDa run was performed.** Commands for those checks are
provided in `SUBMISSION.md`; no external Palomar submission is claimed.

## Credits and license

The-Anh Vu-Le directed the work. ChatGPT agents developed the proof, code, manuscript and
independent reviews. No human line-by-line review or original-author endorsement is asserted.
Apache-2.0; see [LICENSE](LICENSE).
