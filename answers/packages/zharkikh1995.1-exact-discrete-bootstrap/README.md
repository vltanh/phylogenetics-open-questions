# Exact discrete plurality bootstrap responses

**Partial answer to `zharkikh1995.1`.** In a multinomial plurality bootstrap with uniform tie breaking, exact target responses through scale $M$ take at most $2rM^3$ candidate table updates for $r$ rivals. For positive target mass and at most $r\ge1$ positive rivals, scales $1,3,\ldots,r+1$ determine the entire probability multiset with the target distinguished. Fewer than $r$ fixed scales cannot do this for all real laws. Integer partitions give the exact compatible rival counts for empirical response intervals.

The results address discreteness and Monte Carlo uncertainty conditional on informative-site frequencies. Unconditional confidence calibration for general tree estimators remains open.

## Result

An exact dynamic program computes target plurality support at every resample size through `M`, for any finite number `r` of unequal rival categories. It explicitly resolves ties uniformly and avoids a normal approximation. The candidate transition count is at most `2 r M³`. Rolling tables occupy `O(M²)` cells. Integer binomials and powers are precomputed. Arithmetic complexity is distinguished from integer bit complexity.

The first four responses satisfy, with `s_k = sum(q_i^k)`:

- `B1 = B2 = p`.
- `B3 = p(1+p-p²-s2)`.
- `B4 = p+3p²-5p³+2p⁴-3p s2+2p s3`.

Thus the first and third scales identify the actual rival count under the equal-rival restriction, and identify the reciprocal-Simpson effective rival count for arbitrary rivals. Two positive three-rival laws have the same first three responses but fourth responses differing by `1/1152`. This proves that the first and third responses cannot universally predict the fourth under unequal rivals. It is not an impossibility claim for every choice of two scales.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Prior-art and repository audit](PRIOR_ART.md).
- [Proof alignment and review record](PROOF_REVIEW.md).
- [Finite-grid inversion example](RESEARCH_EXTENSION.md).
- [Exact rational implementation](checks/exact_bootstrap.py), [independent checks](checks/verify.py), and [results](checks/verification.json).
- [Lean project](lean/) with [independent Challenge](lean/palomar/DiscreteBootstrap/Challenge.lean), [Solution](lean/palomar/DiscreteBootstrap/Solution.lean), [comparator](lean/palomar/DiscreteBootstrap/comparator.json), and [v0.4 metadata](lean/palomar/DiscreteBootstrap/formalization.yaml).
- [Submission archive](submission/palomar-submission.tar.gz) and [manifest](submission/MANIFEST.sha256).

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean verifies the count-vector recurrence, transition bound, low-scale identities, conditional inversions and positive collision. The general identification theorem, dimension obstruction and finite-grid inverse are manuscript results. The rational implementation has independent enumeration tests.

## Reproduction

From this directory:

```bash
python checks/exact_bootstrap.py 1/2 1/12 5/24 5/24 --maximum 40
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/verify_package.py
python checks/package.py
```

The implementation also offers `--tie strict` and `--tie weak` to quantify tie sensitivity. The paper and Lean library concern uniform random ties.

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use the pinned Lean `v4.37.0-rc1` toolchain and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in `lake-manifest.json`. Run the local comparator against `palomar/DiscreteBootstrap/comparator.json`.

The [literature audit](PRIOR_ART.md) records access to the original abstract and review. The original full article was unavailable.
