# Explicit density for the three-taxon star posterior limit

**Original question: answered in the literature according to the author's update. Mathematical formula: Claimed. Formalization: Partial, source-reviewed and uncompiled.**

This package concerns `steel2007-bayesian.1` in the canonical three-taxon CFN model with a clocklike generating star and proper smooth priors positive at that star. Steel's [author-maintained conjecture list](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf), July 2018 edition, page 5, marks the matching question SC1 **SOLVED** and credits Susko (2008) in its May 2010 update. The original question must therefore be treated as literature-resolved.

The package supplies a proposed explicit density refinement, a global scalar-root inverse, a practical evaluator and partial formalization of a known limiting law. The exact novelty of the inverse-Jacobian expression is **unconfirmed** because Susko's full 2008 article could not be obtained. The paper establishes its mathematical formula independently; it makes no claim of a new resolution of the original open problem. An elementary closed-form inverse is not claimed.

Let `H(z) = integral_0^infinity exp(z*u-u*u/2) du`, `m(z)=H'(z)/H(z)`, and let `Z1+Z2+Z3=0`, with variances 1 and pairwise covariance -1/2. For arbitrary positive local prior weights, `Pi = wi H(Zi) / sum_j wj H(Zj)`. Given an interior posterior vector `p`, a unique scalar `c>0` satisfies

`zi = H^(-1)(c*pi/wi), sum_i zi = 0`.

Its joint density with respect to `dp1 dp2`, with `p3=1-p1-p2`, is

`exp(-sum_i zi^2/3) / (pi*sqrt(3)*p1*p2*p3*(m1*m2+m1*m3+m2*m3))`.

The scalar inverse has explicit finite brackets in logarithmic coordinates. The formula is smooth and positive throughout the open triangle. Under equal weights, its central value is `3*sqrt(3)/2`, and the posterior standard deviation is about `0.2497708`, consistent with Yang's published numerical value.

## Files and use

- `docs/paper.tex` and `docs/paper.pdf`: paper, with full scope and a self-contained canonical likelihood-to-limit derivation.
- `checks/density.py`: floating-point density evaluator; `checks/verify.py` independently checks algebra, inversion, numerical derivatives, kernel integrals and density normalization.
- `lean/StarDensity/`: concrete Gaussian-kernel and inverse/Jacobian proof-script drafts.
- `lean/palomar/StarDensity/`: independent Challenge/Solution, Comparator configuration and metadata.
- `LITERATURE.md`, `THEOREM_MAP.md`, `STATUS.md`: prior-work audit, precise statement correspondence and remaining work.
- `SUBMISSION.md`: reproducible checks and submission instructions.

From this directory:

```sh
python checks/density.py 0.6 0.25 0.15
python checks/density.py 0.6 0.25 0.15 --weights 0.3 2 7
python checks/verify.py
python checks/static_check.py
python checks/build_submission.py
```

The mathematical formula is exact. The evaluator uses ordinary floating point and scalar root finding; its values are not certified enclosures.

## Verification boundary

The Lean files contain full proof scripts for the stated analytic targets, with no proof placeholders in the library or Solution. **They have not been elaborated, compiled or checked by a kernel.** Only the Challenge has intentional theorem placeholders. The paper's central limit theorem, likelihood localization, measure change of variables and inverse-function assembly are explicitly outside this partial mechanization. The formalization does establish the actual half-line Gaussian kernel and its global inverse, rather than assuming an abstract kernel has the required properties.

The result's Claimed status concerns the mathematical formula and its stated scope; the original problem is literature-resolved, and novelty of the proposed refinement remains unconfirmed. No publication acceptance, complete kernel verification, Palomar submission or original-author contact is claimed.
