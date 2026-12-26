# Exact discrete plurality bootstrap responses

**Status: Partial.** This addresses catalogue question `zharkikh1995.1` in a conditional finite multinomial model. The broader request for calibrated phylogenetic confidence remains open.

## Result

An exact dynamic program computes target plurality support at every resample size through `M`, for any finite number `r` of unequal rival categories. It explicitly resolves ties uniformly and avoids a normal approximation. The candidate transition count is at most `2 r M³`; rolling tables occupy `O(M²)` cells. Integer binomials and powers are precomputed. Arithmetic complexity is distinguished from integer bit complexity.

The first four responses satisfy, with `s_k = sum(q_i^k)`:

- `B1 = B2 = p`.
- `B3 = p(1+p-p²-s2)`.
- `B4 = p+3p²-5p³+2p⁴-3p s2+2p s3`.

Thus the first and third scales identify the actual rival count under the equal-rival restriction, and identify the reciprocal-Simpson effective rival count for arbitrary rivals. Two positive three-rival laws have the same first three responses but fourth responses differing by `1/1152`. This proves that the first and third responses cannot universally predict the fourth under unequal rivals. It is not an impossibility claim for every choice of two scales.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Prior-art and repository audit](PRIOR_ART.md).
- [Proof alignment and review record](PROOF_REVIEW.md).
- [Unformalized full-response identification checkpoint](RESEARCH_EXTENSION.md).
- [Exact rational implementation](checks/exact_bootstrap.py), [independent checks](checks/verify.py), and [results](checks/verification.json).
- [Lean project](lean/) with [independent Challenge](lean/palomar/DiscreteBootstrap/Challenge.lean), [Solution](lean/palomar/DiscreteBootstrap/Solution.lean), [comparator](lean/palomar/DiscreteBootstrap/comparator.json), and [v0.4 metadata](lean/palomar/DiscreteBootstrap/formalization.yaml).
- [Submission archive](submission/palomar-submission.tar.gz) and [manifest](submission/MANIFEST.sha256).

## Verification status

The mathematical arguments and pinned Mathlib API references were source reviewed. The proof library and Solution contain no admissions. **The Lean draft has not been compiled or kernel checked.** The independent Challenge deliberately contains benchmark holes. The comparator, NanoDa, axiom-audit script, and Palomar submission have not been run. “Source reviewed” does not mean “machine verified.” No person has reviewed or endorsed this draft.

The draft Lean definitions independently enumerate count vectors before defining the coefficient recurrence; the central proof equates these two constructions. All five numbered paper results have matching Challenge/Solution targets. The Python code is independently tested but is not formally refined to the Lean algorithm. The separate full-response identification note is an unformalized research checkpoint and is not part of the main formalized claims.

## Reproduction

From this directory:

```bash
python checks/exact_bootstrap.py 1/2 1/12 5/24 5/24 --maximum 40
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/verify_package.py
python checks/package.py
```

The implementation also offers `--tie strict` and `--tie weak` to quantify tie sensitivity. The paper and Lean draft concern uniform random ties. The independent checks cover 1,512 count-vector comparisons, 240 ordered-word comparisons, 288 moment checks, 120 equal-rival inverse checks, and explicit zero-padding and tie-rule checks. A 30-rival evaluation through scale 40 uses 301,826 updates and a largest rolling table of 364 cells.

Optional future machine verification, intentionally not performed for this draft:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use the pinned Lean `v4.37.0-rc1` toolchain and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in `lake-manifest.json`. After successful compilation and axiom inspection, run the Palomar comparator against `palomar/DiscreteBootstrap/comparator.json`. Archive preparation is not a claim that these gates passed or that the package has been submitted.

## Scope and priority

The review found no previous approach to this question in the audited repository branches or PR descriptions. Existing delete-half jackknife work ruled out a nearby older question as a fresh target. The finite multinomial law, generating functions, Newton identities, and effective diversity are classical; this draft does not claim them as new. The original Zharkikh–Li paper's abstract and the same authors' review were accessible, but the original full article was not. The audit records this access limitation and does not claim an exhaustive novelty certificate.

The remaining gap is unconditional confidence calibration and application to real phylogenetic site patterns and reconstruction procedures. A fixed conditional response probability is not automatically a confidence level or a posterior probability.
