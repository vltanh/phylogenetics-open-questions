# Unproved follow-on: arbitrarily many curvature changes

This note records a proposed argument, **not an established or formalized result
of the paper or this package**. It is deliberately outside the Palomar targets.

For each fixed positive gamma shape β, it appears possible to construct an
n-atom positive rational true rate law with at least 2(n−1) positive-distance
curvature changes.

Proposed induction: begin with a single positive rate. Suppose an old finite
mixture has strictly positive curvature numerator at zero and an alternating
finite list of strict sign witnesses. Put total mass ε=N^−2 on the old mixture
and mass 1−ε at a new integer rate N.

- At zero, the new numerator divided by N² tends to 1.
- Choose u_N so the new unnormalized exponential mass is (β/2)ε. Then u_N tends
  to zero, and the numerator divided by ε²N² should tend to −β²/4.
- At v_N=6log(N)/N, the numerator divided by ε² should tend to the old numerator
  at zero, hence be positive.
- At every fixed old witness time, the numerator divided by ε² should tend to
  the old numerator at that time.

For sufficiently large N these facts would insert two early changes while
preserving all old witnesses. Rational weights and rates remain rational;
normalizing the mean rate rescales time and preserves the sign sequence.

To promote this argument, prove all limits and the strict ordering of witness
times, formalize the induction and intermediate-value/sign-change argument,
and complete a targeted novelty check. The current manuscript's arbitrary-n
polynomial algorithm does not depend on this proposal. It also does not assert
a sharp support-size bound on the number of changes.
