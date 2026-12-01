# Independent source review

Date: 2026-11-29. Review performed by the coordinating research agent, separately from the agent that wrote the paper and Lean draft. This is an AI source review, not human peer review or Lean kernel verification.

## Mathematical checks

The review followed the complete chain from the literal seven-vertex network to the claimed anomaly interval:

1. Both hybrid-parent switchings display `ab|c`. The fixed age ordering makes every directed edge positive and all leaves contemporaneous.
2. The first-merger integral and survival recursion give the stated stem, donor, native, shared and ancestral coefficients. The pair-law calculation uses the explicitly specified mixture of common and independent inheritance; it is not asserted for every correlated-routing model.
3. Each endpoint contrast is strictly positive at finite positive rates. The curvature is positive. The gain bounds use `1-exp(-x) <= x`, with nonnegative rates and durations.
4. The JC matrix has determinant `x^3/256`. Its marginal normalization gives population logDet `-3 log(x)/4`. The sign of the contrast therefore corresponds to the anomaly direction claimed in the paper.
5. The contrast is exactly `(1-q) E0 + q E1 - h q (1-q)`. The square decomposition, discriminant factorization, signs of both roots, root interval and width were checked algebraically. The strict phase threshold and the equality boundary are consistent.
6. Increasing the common-inheritance mixture weight increases the contrast. At weight one the contrast is a positive convex combination of the two endpoint contrasts.
7. For the uniform construction, the selected low rate `G/(4S)` gives branch budget `G/4`, keeps all rates positive, and leaves the shared and ancestral coefficients fixed. The margin bound holds uniformly on the prescribed closed inheritance interval.

The parent review identified polynomial proof steps where a bare nonlinear-arithmetic call did not explicitly supply the necessary square identities. The authoring agent replaced those steps with direct identities and explicit polynomial combinations. Missing definitions for the rate budget and rate construction were also supplied. The network-switching statement was strengthened from existence of a displaying switching to both switchings.

## Independent computational check

The accompanying independent checker was written separately from the closed-form evaluator. It integrates first-coalescence densities along each population schedule, compares the pair law in 720 cases, checks the phase criterion in 96 rational cases, and verifies the contrast identity symbolically. Its largest observed quadrature discrepancy was `3.885780586188048e-16`.

For the paper's finite example, the independently computed endpoints were approximately `0.004103733254897758` and `0.9965791406227982`, giving width `0.9924754073679004`. These finite checks support the calculations; they do not establish the universal theorems or certify floating-point decisions near the phase boundary.

## Fidelity and prior work

The paper's numbered mathematical results were compared with `Defs.lean`, `Hazard.lean`, `Phase.lean`, `Network.lean`, `Prevalence.lean` and `Main.lean`. The finite-edge integrals are actual interval integrals in Lean. The pair law, JC matrix and graph are explicit definitions; anomaly conclusions are proved from them rather than assumed.

The biological identification of that deterministic pair law with a full NMSC random-genealogy process uses cited sampling consistency and the standard ancestral exponential waiting-time formula. Those background process constructions are not formalized here. Uniform probability and supremum language are interpretations of the exact interval and quantified coverage statements. The manuscript identifies these boundaries explicitly.

Allman, Baños and Rhodes (2022), Proposition 9, was checked against the proposed contribution. The earlier construction already supplies the rare-coalescence mechanism and qualitative independent-inheritance consequences. The paper credits those facts and limits its novelty claim to the exact finite-parameter classification, the specified correlation extension and the quantitative fixed-clock construction.

## Verification boundary

No Lean compiler, kernel replay, executable axiom audit, Comparator, NanoDa or Palomar submission was run. Source checks can establish copied interfaces, absence of intentional proof placeholders and metadata consistency; they cannot establish successful elaboration. The draft must pass those executable checks before it can be described as a machine-verified formalization.
