# susko2004.4 — Exact curvature classification for gamma corrections

**Status: Partial** for the original question. **Claimed** for the precise results below. The Lean implementation is a source-reviewed draft, with no proof holes or custom axioms; it has **not been compiled or kernel checked**.

The catalogue asks when a misspecified evolutionary-distance transformation is concave, convex, or more complicated. This directory settles the full two-point true rate family fitted with a **fixed continuous gamma correction**, and gives an explicit convex-tail certificate for every finite distribution of strictly positive true rates.

## Results

Let the true rates be 0 ≤ a < b with probabilities p and 1−p, and let β > 0 be the fitted gamma shape. With L(t) = p exp(−at) + (1−p) exp(−bt), the known population correction is g(t) = β(L(t)^(−1/β)−1). Set z(t) = ((1−p)/p) exp(−(b−a)t). The actual second derivative has the sign of

    H(z) = a² + (2ab − β(b−a)²)z + b²z².

- For a > 0 and β(b−a)² ≤ 4ab, curvature is nonnegative everywhere. Equality can give an isolated zero without a sign change.
- Above that threshold, the two positive roots of H give a complete zero-, one-, or two-change decision procedure, with exact logarithmic crossing times.
- A true invariant class (a = 0) has H(z) = b²z(z−β), hence an eventually concave tail.
- The mean-one rational example a = 1/10, b = 2, p = 10/19, β = 1 has curvature signs +, −, +, with changes near 0.0624 and 2.9801 in the eigenvalue-scaled distance coordinate.
- For any finite positive true rate support, after merging repeated minimum atoms, the manuscript gives a computable T beyond which g''(t) > 0.

The implementation proves the derivatives of the exponential sums and of the actual correction. The finite-support result proves its tilted-tail bound from the rates and weights.

## Prior work and selection

Susko, Inagaki and Roger (2004) posed the broad question. Soubrier et al. (2012), equation (10), already derived the discrete-true/continuous-gamma correction; their Theorem 1 and appendix give the local variance criterion and divergence of g(t)/t for finite positive support. Those results are **not claimed as new**. The proposed extension is the exact global two-atom curvature classification and an explicit finite-distance certificate for the sign of g''.

All 286 available PR titles/bodies and 307 branch root trees were screened before work. No prior exact-ID or directory attempt for susko2004.4 was found. Related PR #11, susko2004.1, was read in full and excluded: it concerns fixed single-rate K80/HKY/TN93 underestimation. See [literature.md](docs/literature.md) and [selection-audit.json](docs/selection-audit.json).

## Files and checks

- [Draft paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- Lean implementation in lean/RateCurvature/.
- Independent Challenge, matching Solution, Comparator configuration, and formalization.yaml v0.4 in lean/palomar/RateCurvature/.
- Axiom-audit commands in lean/scripts/Audit.lean.
- Exact rational classifier and independent arithmetic/finite-difference checks in checks/.
- [Verification record](docs/verification.md) separates executed checks from unexecuted Lean and Palomar validation.

Run the executable checks from this directory:

    python3 checks/verify.py
    python3 checks/audit_sources.py
    python3 checks/classify.py

For other rational parameters:

    python3 checks/classify.py --a 1/10 --b 2 --p 10/19 --beta 1

The classifier uses exact rational comparisons to select its phase. Displayed radicals and crossing times use floating-point arithmetic; when those displays overflow, underflow, or encounter a numerical domain error, they return null with a warning while preserving the exact phase and change count. A zero at t = 0 is reported separately from a positive-distance curvature change.

## Palomar handoff

The layout and dependency pins follow fischer2025-perfect.3-fixing-taxon-extremum. The Challenge imports only Mathlib and repeats the definitions independently. Only the Challenge contains intentional proof holes. The Solution repeats identical definitions and theorem signatures, then calls the implementation.

From lean/, a future verifier can run:

    lake build
    lake env lean scripts/Audit.lean

Then run Palomar's Comparator with palomar/RateCurvature/comparator.json. These commands are instructions for the recipient; **none was executed in this work**, and no Palomar submission is claimed.

## Limits

The result is a population curvature diagnostic, not an alignment estimator. Curvature signs are not the signs of g(t)−t. The paper does not solve arbitrary true rate distributions, estimated gamma shape, finite-category gamma fits, general multiple-eigenvalue models, or joint tree likelihoods. Its topological motivation follows the cited authors; it does not claim a new universal inconsistency theorem.

AI-assisted research and formalization draft. No human endorsement or external peer review is represented.

## Submission handoff

[SUBMISSION.md](SUBMISSION.md) lists the entry points, remaining formal checks, and archive contents. [submission.zip](submission.zip) is the complete handoff package; `MANIFEST.sha256` and `submission.sha256` record its integrity.
