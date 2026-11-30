# Proposed closure of the exact-oracle algorithm question

**Status: proposed mathematical extension under review. It is not part of the
16 formal theorem targets, and is not a completed Lean proof of the original
algorithm's nonconvergence.**
The main paper and Challenge assert the explicit field obstruction and quantitative
error certificates. This document supplies the geometric specialization, with each
external input exposed.

## Candidate theorem

For arbitrarily small positive b <= 1/8, the 2021 symmetrized successive-projection
algorithm with exact global projection, from I_4 to C(b) ⊕ C(2b), does not converge
on an initial fixed-time interval to an intrinsic geodesic of Wald space. The same
construction embeds into larger taxon sets by adding isolated leaves.

This concerns the original successive scheme, not the different 2024 straightening
iteration. It makes no assertion about a particular numerical optimizer.

## 1. Global projection reduces locally to two scalar projections

Let P be SPD(4) with affine-invariant distance. Let C be the smooth embedded
submanifold of positive-definite matrices with diagonal one. C is closed relative
to P, and P is proper, so nearest points in C exist.

The tubular-neighborhood theorem gives a smooth unique local projection near I.
Near I this is also the unique global projection. Otherwise take targets P_n -> I
and competing global minimizers Q_n. Since I is an admissible competitor,
d(P_n,Q_n) <= d(P_n,I) -> 0, hence Q_n -> I. Eventually those minimizers lie in the
same local tubular neighborhood, contradicting uniqueness. Local uniqueness alone
would not be sufficient; this argument globalizes it.

An ambient geodesic between C(r1)⊕C(r2) and C(s1)⊕C(s2) is block diagonal and is
invariant under both within-pair swaps and congruence by diag(1,1,-1,-1). Each
congruence is an affine-metric isometry preserving C. Uniqueness forces the full
correlation projection to have those symmetries. The sign symmetry kills the
off-block entries and the diagonal constraint fixes each diagonal to one. Thus
its projection is C(z1)⊕C(z2).

For one block the target log coordinates (A,C0) lie on the chord from
(a(r),c(r)) to (a(s),c(s)). Squared distance to C(z), up to a fixed positive metric-normalization factor, is
(a(z)-A)^2+(c(z)-C0)^2. Its derivative is
2[a(z)-A+z(c(z)-C0)]/(1-z^2).
For 0 <= r <= s the derivative is negative below r and positive above s when
z >= 0. Negative z cannot minimize when A >= 0: reflection changes the sign of
a(z), preserves c(z), and strictly reduces the first square if A>0. If A=0,
both chord endpoints are zero and the target is exactly C(0). Thus z lies in
[r,s].

The projected pair-block matrix is a Wald forest. A unique global minimizer over
the larger correlation manifold that belongs to Wald space is also the unique
global Wald minimizer. This does not invoke block-pinching contraction.

Choose the rectangle [0,b] × [0,2b] sufficiently small that every ambient chord
between its points lies in the tubular neighborhood. Continuity of the ambient
geodesic map and compactness permit a uniform choice. The scalar interval
property keeps every subsequent iterate in this rectangle. Every exact full-Wald
projection step therefore agrees with the two scalar projections.

## 2. Uniform finite-step expansion

Write Q_alpha(x,y) for the first endpoint after the ambient alpha-step and
projection. Smoothness gives, uniformly on the compact rectangle,

Q_alpha(x,y) = x + alpha P(x,y) + O(alpha^2).

Its alpha derivative at zero is the tangent projection, which gives the explicit
P in the paper. A bounded second derivative on a compact neighborhood gives the
uniform remainder and a local Lipschitz stability bound 1+L/k for the joint
step map on a fixed initial interval 0 <= j/k <= T < 1/2. Choose T positive
and small enough that the local ODE solution exists throughout this interval.
This restriction stays strictly before any central meeting or termination step.

The original indexing is alpha=1/(k-j) at the update from index j to j+1. With
h=1/k this is alpha=h/(1-jh), the Euler clock of

x'=P(x,y)/(1-t), y'=P(y,x)/(1-t).

For this choice of 0 < T < 1/2, the field and its derivatives are bounded on
[0,T] in the rectangle. The local
ODE solution has reference-step defect O(h^2). The two local defects and
stability give e_(j+1) <= (1+Lh)e_j + D h^2.

The Lean theorem one_step_error derives this recurrence from those three local
estimates; mesh_error_bound proves e_j <= D h T exp(LT) for jh <= T. This is a
uniform rate, not convergence of just the first step. Its SPD/Wald specialization
is paper-level; no assumption says that convergence itself already holds.

## 3. The limit is not locally minimizing

For every 0<b<=1/8 the paper proves that the limiting left front has initial
velocity (a(b),a(2b)) and acceleration (A(b),A(2b)) with positive determinant.
The product metric has zero connection coefficients at zero. Its covariant
acceleration is therefore not parallel to velocity. This persists under every
common smooth increasing clock change.

For positive times sufficiently close to zero both correlations are positive.
The nonzero geodesic curvature persists on a short positive-time interval by
continuity. The curve is not locally length minimizing even among paths inside
the pair product; a shorter path in that product is also a Wald path. No
geodesic convexity of the product in the entire Wald space is assumed.

The uniformly convergent initial fronts thus cannot converge to an intrinsic
geodesic segment. Restricting to an initial interval avoids any additional issue
at the central meeting time or at the last-point indexing in the original paper.

## Formalization boundary

Encoded in Lean: explicit logarithmic derivative formulas; uniform ratio and
curvature determinant; clock invariance; three-term metric error estimate;
finite Gronwall and explicit O(h) bound.

Not encoded: SPD properness and tubular projection; actual matrix symmetries;
scalar minimizer interval property; smooth uniform Taylor specialization and ODE
existence; nonzero covariant curvature implying local nonminimality in the
concrete submanifold. These are substantial standard-geometry bridges. Until
represented and checked, the formal package remains Partial.
