# Gaussian distance laws for planar fans

**Catalogue status: Partial. Planar mathematical results: Claimed.**

This answers a broad planar part of [`mitchell2019.5`](https://doi.org/10.1214/19-EJS1576): explicit testing distributions for unions of linear constrained models. For **any finite union of rays and closed angular sectors in the plane**, the paper derives the exact Gaussian squared-distance density for an arbitrary mean. Each complementary angular gap contributes two normal-density/normal-tail terms; a gap wider than π contributes one bounded angular integral. An arbitrary known positive-definite covariance is handled by whitening.

The strongest characterization is at the singular vertex: **two such fans have the same central squared-distance law exactly when their unordered angular-gap multisets agree.** The law does not recover circular order. A finite certificate uses one profile value and at most `2m+1` derivative values for fans with at most `m` gaps. These are exact function evaluations, not a sample-complexity claim. Equally spaced rays uniquely minimize every positive upper tail for a fixed ray count.

## Deliverables

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex): paper, proofs, prior work and precise formal scope.
- [`checks/fan_law.py`](checks/fan_law.py): Gaussian density, tail, atom and critical-value calculator, including covariance whitening.
- [`lean/PlanarFan/`](lean/PlanarFan/): reviewed uncompiled Lean proof-source library.
- [`lean/palomar/PlanarFan/`](lean/palomar/PlanarFan/): **18 independent Challenge/Solution targets**, Comparator configuration and official-v0.4 metadata.
- [`checks/SELECTION.md`](checks/SELECTION.md), [`checks/VERIFICATION.md`](checks/VERIFICATION.md), [`STATUS.md`](STATUS.md): audit, exact scope and remaining work.
- [`SUBMISSION.md`](SUBMISSION.md): packaging and future verification instructions. The archive is prepared for submission; it has not been submitted.

## Closed density at the vertex

Let β₁,…,βₘ be the complementary gap widths, `c_j=cot(min(β_j/2,π/2))`, and `E=Σ max(β_j−π,0)`. For `t>0`,

\[
f(t)=f_{\chi^2_1}(t)\sum_j\overline\Phi(c_j\sqrt t)
 + \frac{E}{2\pi}f_{\chi^2_2}(t).
\]

The atom at zero is `1−Σβ_j/(2π)`. A single ray gives `½χ²₁+½χ²₂`; a line gives `χ²₁`. The full plane has an empty gap list and a unit atom. The origin-only cone is a separate trivial `χ²₂` case and is outside the nonzero-fan input representation.

After dividing the density at `x²` by `fχ²₁(x²)`, differentiation gives a finite exponential mixture. A Vandermonde system identifies the positive cotangents and their multiplicities, the number of gaps at least π, and the wide-gap excess. These recover all widths. For example, gap orders `(1,2,3,6)π/6` and `(1,3,2,6)π/6` are noncongruent four-ray fans with the same law.

## Calculator

The formulas are exact Gaussian mathematics; this implementation uses ordinary floating-point quadrature. The reported quadrature estimate is **not** an interval certificate. Supplying a mean does not validate an estimated-nuisance or non-Gaussian test.

```sh
python checks/fan_law.py --rays-deg 0 120 240 --mean 1 0 --statistic 2 --alpha .05
python checks/fan_law.py --gaps-deg '[[0,60],[90,180],[240,330]]' --statistic 1
python checks/fan_law.py --rays-deg 0 120 240 --mean .4 -.8 \
  --covariance '[[2,.4],[.4,1]]' --statistic 2
```

For the first example, the Gaussian upper tail is approximately `0.1064348880` and the 5% cutoff is `2.9887080088`. Inputs use degrees for angles, original coordinates for the mean/covariance, and a squared Mahalanobis distance for the statistic when covariance is supplied. Finite inputs and symmetry/positive definiteness are checked. Only exactly identical floating-point ray angles after modulo reduction are merged.

## Exact paper–Lean scope

The formal targets are real mathematical components, not assumptions of the paper's main conclusion:

| Statement | Lean declaration |
| --- | --- |
| Exact closest point and attained minimum on a ray | `ray_distance_isLeast` |
| Rejection event equivalent to all nonnegative points on all supplied unit rays | `reject_iff_all_ray_points` |
| Half-angle unit ray and exact bisector certificate | `halfangle_unit`, `halfangle_bisector`, `halfangle_edge_cell` |
| Actual Gaussian rejection-mass polar integral identity | `gaussianRayTail_eq_polar` |
| Gaussian polar-density expansion | `gaussian_polar_factor` |
| Derivative of actual endpoint interval-integral primitive | `edgeSquaredCDF_hasDerivAt` |
| Grouped normal-tail profile derivative | `tailProfile_hasDerivAt` |
| Signed finite exponential-mixture identifiability | `exponential_samples_identify` |
| Exact finite profile certificate | `finite_profile_certificate` |
| Full uniqueness of grouped normal-tail profiles | `normal_tail_profiles_equal_iff` |

The global angular partition for arbitrary circle-arc unions, the complete Gaussian Fubini assembly, atom and radial antiderivative, trigonometric reconstruction of gap multisets, and Jensen comparison have mathematical proofs in the paper but are not yet assembled into Lean theorems. The library does **not** assume the main density law and label it proved. These remaining formal bridges mean this is not a complete formalization of every paper statement.

**No Lean elaboration, compilation, kernel checks, runtime axiom audit, Comparator or NanoDa run has occurred.** The library/Solution have complete draft proof bodies and no project axioms or placeholders. Only Challenge intentionally contains `sorry`. Static source review cannot establish kernel acceptance.

## Prior work and limits

Mitchell–Allman–Rhodes' symmetric three-ray density and Gaussian approximation framework, Lin–Lindsay's convex cone results, Delmas's nonconvex spherical-cone work, and classical Vandermonde/Prony identifiability are credited. The documented repository screen found no earlier attempt on this question; PR #55 on a different Mitchell question was excluded. Full priority certification and human specialist review remain pending.

Arbitrary-dimensional unions, uniform non-Gaussian approximation bounds, nuisance calibration for an actual sampling model, stable recovery from noisy densities, and certified numerical integration remain open. The result is an exact planar Gaussian calculation and characterization, with the original catalogue question still Partial.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/static_check.py
python checks/build_submission.py
```

The future Lean commands are in `SUBMISSION.md`; they have not been run. Lean and Mathlib use the reference package's pinned versions. The user directed the research; OpenAI Codex/GPT-6 Astra Pro drafted the mathematics, implementation and formal source. No original author has been contacted. Apache-2.0.
