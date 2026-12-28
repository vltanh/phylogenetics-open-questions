# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean compares marginal calls for arbitrary nonnegative nonzero messages and computes correlations of a finite CFN law. It classifies interior attachments from explicit path arrays with nonnegative overlaps and positive total weight on each side. The interval result is conditional on simultaneous enclosures. The tree reduction, Hoeffding coverage and numerical implementation are separate arguments. The calibrated rule assumes a known CFN backbone and a true interior attachment. Graph paths give the array representation in the manuscript.

## Argument

The likelihood extrema are attained by concentrating the message opposite the observed short-edge bit. Shared flips cancel in the finite expectations and copying makes the wrong neighbor win by t. A common path shift factors out of each weighted exponential sum. Nonnegative overlap gives a one-sided bound on a wrong edge. Applying the decreasing log transform in reverse order and subtracting opposite endpoints encloses the coordinate. Strict containment certifies the inside case.

## Numerical checks

The [solver](checks/certify.py) uses exact fractions for input masses, empirical correlations and weighted sums. For each calibration message the two directed computations start with lower and upper bounds on a positive mass. Multiplication by positive exponential bounds and summation preserve the enclosure. Each exponential, natural logarithm and square root uses [Python decimal arithmetic](https://docs.python.org/3/library/decimal.html) with the neighboring representable value taken on the required side. The confidence radius uses the upper bound. The normalized error radius is multiplied by the total mass on that side before the log transform of the unnormalized ratio.

The reported coordinate and pendant intervals use outward rounding. Acceptance also requires strict containment with the input edge length. Insufficient precision or a nonpositive lower bound can cause abstention. Numerical correctness relies on the arithmetic implementation. The kernel verifies the deterministic inequalities used to interpret valid enclosures.

The [tests](checks/verify.py) compare directed messages to explicit path lengths, enumerate exact likelihoods and CFN moments, perturb correlated features and check endpoint abstention against high-precision examples. The [local source check](lean/scripts/source_check.py) compares the copied definitions and theorem headers.
