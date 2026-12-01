# Source-model and mathematical review

Review date: 1 December 2026. The recommended question status is **Claimed**: the
manuscript gives a complete mathematical joint weak-limit density under the
original assumptions. Its Lean coverage is the explicitly listed analytic core.
No complete published joint-density answer has been verified in this review.

The primary source is [Steel and Matsen (2007), pp. 1075–1077](https://matsen.fredhutch.org/papers/steel2007bayesian.pdf).
It uses the clocklike three-taxon binary symmetric likelihood, a fixed finite
positive generating star edge, equal topology probabilities, and a common smooth
bounded branch prior that is positive near the star. The manuscript covers those
assumptions by taking equal topology weights and the same prior on each resolution.

For an independent algebraic check, set `a = exp(-4 t1)` and
`b = exp(-4(t0+t1))`. The source likelihood becomes

- `p0 = (1+a+2b)/4`;
- `pi = (1+a-2b)/4` for the resolved topology's favored pattern;
- `pj = (1-a)/4` for each other nonconstant pattern.

The manuscript's coordinates are `r = (1+a+2b)/4` and `s = (a-b)/6`, which recover
these three expressions exactly. At the generating star, `a=b=A0>0`; the absolute
branch-coordinate Jacobian is `2 A0²`. It is common to the three resolutions.
Consequently the original equal topology probabilities and common branch prior
give equal local weights in the displayed density. No additional source-model
restriction is introduced by that specialization.

The mathematical review checked the full transition to the density:

1. The finite multinomial likelihood gives Fisher information
   `Ir=1/[r0(1-r0)]` and `Is=6/q0`, with zero mixed information. The standardized
   three efficient scores have unit variances, covariance `-1/2`, and zero sum.
2. Proper priors control the likelihood integral away from the true probability
   vector by a uniform relative-entropy bound. Inside a fixed neighborhood,
   positive cell frequencies give a negative-definite likelihood Hessian.
   On bounded-score events this supplies the integrable Gaussian tail bound
   used in the manuscript's uniform local Laplace approximation. Continuity and
   positivity of the prior at the star provide its leading local weight.
3. The common nuisance integral cancels from posterior ratios. The multinomial
   central limit theorem and continuous mapping theorem therefore yield the
   stated normalized half-line Gaussian-kernel law.
4. The scalar-root argument gives a global inverse on the open probability
   triangle. The positive Jacobian is `p1*p2*p3*(m1*m2+m1*m3+m2*m3)`. Combining it
   with the Gaussian-plane density gives the displayed joint density with
   respect to `dp1 dp2`, including its normalization and central value.

The full paper argument answers the source question. The finite-sample posterior
law is discrete; the density is that of its weak limit. The Gaussian probability
law, statistical limit, inverse-function assembly and probability change of
variables are paper arguments and are not presented as Lean theorems.

All 41 original public Lean theorem signatures are preserved. The original
`Defs.lean` is byte-identical; existing API/elaboration repairs affect proofs.
The full pinned build, 21 target axiom audits, 190-declaration library audit and
Comparator under Lean and NanoDa passed. Fresh symbolic and numerical checks
reproduced the original receipt exactly; numerical quadrature remains an
approximation rather than a certified integration bound.

[Steel's SC1 update, p. 5](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf)
marks the related joint-or-marginal formulation solved and credits Susko (2008).
That attribution does not establish which joint expression appears in the
unavailable article. [Susko's later author manuscript](https://www.mathstat.dal.ca/~tsusko/doc/Syst-Biol-2014-Susko-sysbio-syu099.pdf)
describes his 2008 study as a four-taxon treatment. Publication priority for the
present explicit expression remains unconfirmed; a Solved literature label would
require verifying a complete published answer to the original joint question.
