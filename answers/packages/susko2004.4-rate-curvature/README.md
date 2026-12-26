# Exact curvature classification for gamma corrections

**Partial answer to susko2004.4.** For a fixed gamma correction and $n$ distinct nonnegative true rates of which $m$ are positive ($m>0$), the second derivative has at most $n+m-2$ real zeros counting multiplicities. Mean-one rational laws attain this bound by simple positive-distance zeros uniformly over compact positive shape intervals. Smooth rate densities can produce arbitrarily many changes. A quadratic gives the two-rate phase diagram and a polynomial classifier handles rational data.

Lean proves the distinct-zero upper bound for arbitrary finite supports, the two-rate phase diagram via the roots and odds, a rational witness, a positive-support tail bound and the rate-lattice reduction. Multiplicities, sharpness and smooth densities are manuscript arguments. Sturm isolation and certificate checking are external.

The catalogue asks when a misspecified evolutionary-distance transformation is concave, convex, or more complicated. This directory gives a complete exact classifier for **arbitrary finite rational true rate laws and a fixed rational continuous-gamma shape**, a closed-form classification for all two-point true rate laws, and an explicit convex-tail certificate for every finite distribution of strictly positive true rates.

## Results

For any finite rational true rate law, write the rates as a + δkᵢ with nonnegative integers kᵢ. With x = exp(−δt) and Pⱼ(x) = Σᵢ wᵢrᵢʲxᵏⁱ, the actual second derivative has the sign of the rational polynomial

    B(x) = (β+1)P₁(x)² − βP₀(x)P₂(x).

For a nonzero polynomial, exact root isolation on 0 < x < 1 therefore gives every curvature zero, multiplicity and sign interval. The implementation merges repeated rates, allows an invariant atom, distinguishes t = 0 roots and tangencies, and emits exact rational certificates. A three-rate example has four simple changes with signs +, −, +, −, +. The Lean library proves the analytic/polynomial bridge, inverse correspondence, finite zero set, and degree/zero-count bound. Classical Sturm root isolation and its certificate checker are **external components, not formalized in this Lean project**.

## Two-rate classification

Let the true rates be 0 ≤ a < b with probabilities p and 1−p, and let β > 0 be the fitted gamma shape. With L(t) = p exp(−at) + (1−p) exp(−bt), the known population correction is g(t) = β(L(t)^(−1/β)−1). Set z(t) = ((1−p)/p) exp(−(b−a)t). The actual second derivative has the sign of

    H(z) = a² + (2ab − β(b−a)²)z + b²z².

- For a > 0 and β(b−a)² ≤ 4ab, curvature is nonnegative everywhere. Equality can give an isolated zero without a sign change.
- Above that threshold, the two positive roots of H give a complete zero-, one-, or two-change decision procedure, with exact logarithmic crossing times.
- A true invariant class (a = 0) has H(z) = b²z(z−β), hence an eventually concave tail.
- The mean-one rational example a = 1/10, b = 2, p = 10/19, β = 1 has curvature signs +, −, +, with changes near 0.0624 and 2.9801 in the eigenvalue-scaled distance coordinate.
- For any finite positive true rate support, after merging repeated minimum atoms, the manuscript gives a computable T beyond which g''(t) > 0.

The implementation proves the derivatives of the exponential sums and of the actual correction. The finite-support result proves its tilted-tail bound from the rates and weights.

## Prior work

[Susko, Inagaki and Roger](https://doi.org/10.1093/molbev/msh159) ask the broad question. [Soubrier et al.](https://doi.org/10.1093/molbev/mss140) give the correction in equation (10), the local variance criterion and divergence of g(t)/t for finite positive support. See [literature.md](docs/literature.md).

## Files and checks

- [Draft paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- Lean implementation in lean/RateCurvature/.
- Independent Challenge, matching Solution, Comparator configuration, and formalization.yaml v0.4 in lean/palomar/RateCurvature/.
- Axiom-audit commands in lean/scripts/Audit.lean.
- Exact classifiers, root/interval certificates and independent arithmetic checks in checks/.
- [Verification record](docs/verification.md) and [exact witness bounds](docs/NEXT_WORK.md).

Run the executable checks from this directory:

    python3 -m pip install -r checks/requirements.txt
    python3 checks/verify.py
    python3 checks/verify_finite.py
    python3 checks/audit_sources.py

Classify an arbitrary finite rational rate law:

    python3 checks/classify_finite.py --rates 1,10,100 \
      --weights 1/1000000,1/1000,998999/1000000 --beta 1

The default produces this same three-rate example. [finite_example.json](checks/finite_example.json) contains its exact polynomial, rational isolating intervals, multiplicities, Sturm counts and sign samples. Rates need not have mean one; the mean is reported, and rescaling all rates rescales time. Degree can grow substantially after rational denominators are cleared; no polynomial bound in binary input length is claimed.

For other rational parameters:

    python3 checks/classify.py --a 1/10 --b 2 --p 10/19 --beta 1

The classifier uses exact rational comparisons to select its phase. Displayed radicals and crossing times use floating-point arithmetic; when those displays overflow, underflow, or encounter a numerical domain error, they return null with a warning while preserving the exact phase and change count. A zero at t = 0 is reported separately from a positive-distance curvature change.

## Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/RateCurvature/comparator.json`

The curvature of the population correction need not agree in sign with g(t)−t. Estimating the shape, fitting discrete gamma categories and optimizing joint tree likelihoods are separate problems.

[Local checks](SUBMISSION.md) accompany the [source bundle](submission.zip).
