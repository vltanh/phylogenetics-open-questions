# Original model and proof review

Reviewed 1 December 2026 against the original PR #558 head
`889551daff795f8190109938a37c6f9435685e30`, the full manuscript and Lean
sources, and the original [1967 paper](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x).
The original PDF was read from the local paper library, including printed
pages 560–562 and equations (1)–(6).

## Literal algorithm

The source scales physical time by twice the Brownian variance rate. In its
`p`-dimensional coordinates, the branch negative log likelihood is squared
Euclidean length divided by duration plus `(p/2) log(duration)`. Thus `p=2`
gives precisely this package's objective. Expected squared length is also
the rescaled duration in this dimension, so the time least-squares target
uses the same units. The two-dimensional specialization is essential and
stated explicitly.

Equation (3) solves the spatial likelihood equations with times fixed.
Equations (5)–(6) then minimize the **unweighted** residual sum of squares
between actual squared spatial branch lengths and their durations. The source
iterates these two blocks and asks whether the resulting hybrid solution
approaches a local likelihood maximum in regular examples. The branch set
includes both edges incident to the root; contemporaneous tip ages are fixed.
The source later discusses a possible Yule-time term and omits it in its
example. This package uses exactly the stated joint objective, with ancestral
coordinates treated as parameters and the same omission.

These details distinguish the target algorithm from pairwise-distance least
squares, full joint likelihood Newton steps, and ancestral marginal likelihood.
Felsenstein's [later account](https://doi.org/10.47248/hpgg2202030004) explains
that his solution to the ancestral-coordinate singularities instead integrated
those coordinates out. That is a different objective. The reviewed primary
sources did not establish a published regular counterexample to this specific
hybrid convergence assertion. This limited search does not certify exhaustive
publication priority.

## Counterexample and regularity

At an interior fixed point the two root spatial equations imply equal squared
length divided by squared duration. The unweighted root-age normal equation
sets the sum of squared lengths equal to the sum of durations. Together these
give the exact root score in Theorem 1. For the resolved three-tip topology,
the two root-child ages differ, so the two root incident durations differ and
the score is positive. Two simultaneous tips give the stated equal-duration
boundary case in a smaller topology.

For the explicit noncollinear tips `(0,sqrt(7))`, `(0,-sqrt(7))`, `(11,0)`,
strictly positive quadratic spatial energy gives the unique spatial fit for
each `0<t<T`. Completing the time least-squares square gives its unique fit.
The resulting ratio update preserves `s>1` and contracts the error about 3
by at most `4/5`. Each ratio stays between its initial value and 3. The age
updates are continuous and strictly positive on that closed interval, and the
new internal duration is positive there too. Including the initial ages gives
a compact region of positive durations for each individual orbit. Thus the
counterexample does not exploit convergence to a collapsed time branch.

The spatial fits also have positive edge lengths on this ratio interval.
The limiting squared lengths are `(8,8,16,36)` and limiting durations are
`(52,52,104,156)/5`. The simultaneous log-age score is exactly `7/13`.
The actual likelihood therefore is not stationary at the attracting limit.

The strict peak proof first minimizes all spatial coordinates, then age at
fixed ratio. A cubic is negative at 3, positive at 4, and strictly increasing
between them, giving the unique profile minimum inside that interval. Equality
in each preceding minimization forces its original spatial/age optimizer.
Consequently the full likelihood has a strict interior local maximum at the
resulting ratio. Starting the original hybrid iteration at that peak moves it
toward 3 and away from the peak. This also excludes an explanation based only
on a poor starting point or on failure to have any regular local optimum.

The counterexample gives a complete negative answer to the asserted convergence
guarantee under the literal historical model. It remains **Claimed**, because
the complete answer is this unpublished result; kernel verification alone
does not make it a verified literature solution.

## Separate weighted modification

The inverse-square duration weights are a proposed modification. They are not
substituted into the historical iteration. Multiplying the weighted normal
equations by the displacement gives a nonpositive likelihood derivative, strict
whenever the duration displacement is nonzero. Zero displacement satisfies the
normal equations exactly when the time score vanishes. Positive durations give
an open feasible neighborhood, so a small step with negative derivative reduces
the likelihood loss. The Armijo argument is a standard sufficient-decrease
consequence; it does not prove global convergence or remove boundary singularities.

## Formal targets and repairs

All 22 original library theorem headers and all 22 independent Challenge/Solution
targets are preserved. The 21 mathematical definitions and the standalone
Challenge and Solution are byte-identical to the PR. Repairs affect proof
elaboration only: explicit negated division, normalized quotients, a scoped
conversion step, simplified identity functions, denominator positivity, an
explicit field-simplification discharger, and the correct upper-neighborhood
lemma for a negative derivative. No hypothesis or conclusion changed.

The selected targets prove the root score, spatial and time square completions,
update, contraction estimate, ratio/age limits, nonstationary scaling derivative,
strict full interior peak and departure from it, and weighted derivative facts.
Coordinate-limit continuity, compactness of each orbit, the interpretation as
a likelihood counterexample, and the Armijo backtracking consequence are written
mathematical deductions. They are not separate Lean target declarations.

The full pinned build and all 22 selected target dependency audits pass.
The repaired whole-library traversal pairs module names with their own module
data and audits all 108 library/Solution declarations, allowing only `propext`,
`Classical.choice`, and `Quot.sound`. Comparator accepts all 22 targets under
NanoDa and Lean's default kernel in one invocation. The old unavailable custom
checker names were replaced by the pinned Comparator's supported both-kernel
configuration. Exact source hashes and original interfaces are recorded in
`checks/target-fidelity.json`.

The original standard-library checker passes 105 rational spatial/time solves,
fixed-point and score checks, departure from the numerical peak, and weighted
descent. A separate SymPy checker derives both normal-equation solutions from
the historical objectives and checks 11 symbolic identities and score facts.
Numerical peak approximation and floating line-search comparisons are labelled
as numerical; the strict peak and convergence results have exact proofs.
