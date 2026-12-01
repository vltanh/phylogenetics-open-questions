# Faster specialization checkpoint

**Status: handwritten deduction; unformalized and unimplemented.** This note is
separate from the manuscript's numbered results, Lean targets, and supplied
`O(N + m²)` implementation. It records a stronger route using the published
quadratic tree total-variation algorithm. It does not claim a new generic TV
algorithm, completed implementation, or kernel verification.

## 1. Suppressed unary paths preserve all marginal availability

First perform the manuscript's pendant pruning. Consider a maximal directed path
from retained vertex `u` to retained vertex `v` whose interior vertices are all
unknown and have exactly one child. Replace the path by one directed unit edge.
The endpoints may be fixed or unknown; retain an unknown original root even when
it has one child.

For fixed endpoint states `s,t`, the minimum path cost is precisely
`cost_lambda(s,t)`. If `s=t`, the unique minimizing path is constant. If `s≠t`,
every minimizing path changes state exactly once, with that change allowed on
any edge. Additional changes contain a pair of opposite changes and add the
strictly positive cost `1+lambda`. Consequently contraction preserves the
minimum and all optimal endpoint labelings.

For any interior vertex `w` and any optimal endpoint pair `(s,t)`, the states
available at `w` in minimum-cost extensions are exactly `{s,t}`. When the
endpoints differ, put the single change before or after `w`; both placements
exist because `w` is interior. Taking the union over all optimal endpoint pairs
therefore gives the exact identity

\[
\mathcal A_w(\lambda)=\mathcal A_u(\lambda)\cup\mathcal A_v(\lambda).
\]

No joint-endpoint oracle is required for this identity: any state available at
one endpoint occurs in some optimal endpoint pair, which can be extended with
that state at `w`. Hence the threshold pairs satisfy

\[
L_w=\min(L_u,L_v),\qquad U_w=\max(U_u,U_v).
\]

Every interior vertex of the same path has this pair. The formula preserves
flat availability intervals and ties; it makes no assertion that arbitrary
simultaneous choices of available states are compatible. After reconstructing
these paths, restore pendant vertices by copying their attachments as in the
main manuscript.

## 2. Remaining unknown vertices have positive divergence

After pruning and contracting all unknown nonroot unary vertices, each remaining
unknown nonroot has at least two children, so its divergence `b=outdegree−1` is
positive. An unknown root has at least one child when observations exist, giving
`b=outdegree>0`. Contraction preserves these endpoint degrees. Fixed internal
vertices remain fixed and may have arbitrary degree.

Compress fixed vertices as in the manuscript. On the resulting unknown forest
with `k≤m` vertices the binary energy, up to an irrelevant constant, is

\[
E_\theta(x)=\sum_i(a_i+b_i\theta)x_i+
                 \sum_{ij}|x_i-x_j|,\qquad b_i>0.
\]

The empty forest and the no-observation case are handled directly. Consider the
strictly convex, coercive continuous energy

\[
F(y)=\sum_i\left(a_i y_i+\frac{b_i}{2}y_i^2\right)
                  +\sum_{ij}|y_i-y_j|.
\]

It has a unique minimizer `y*`. Its coordinates determine **all** binary marginal
thresholds, with the convention

\[
x_i=1\quad\text{when }\theta<y_i^*,\qquad
x_i=0\quad\text{when }\theta>y_i^*.
\]

Both states are available when `theta=y_i*`. The following argument establishes
the equality case explicitly, rather than importing a tie convention from a
binary-threshold theorem.

At `y*`, choose antisymmetric edge subgradients
`sigma_ij∈sign(y_i*−y_j*)` satisfying
`a_i+b_i y_i*+sum_j sigma_ij=0`. For every binary labeling,

\[
E_\theta(x)\ge
\sum_i b_i(\theta-y_i^*)x_i.
\]

This follows from `|x_i−x_j|≥sigma_ij(x_i−x_j)` and stationarity.
Both labelings `x_i=1[y_i*>theta]` and `x_i=1[y_i*≥theta]` attain equality and
minimize the right-hand side coordinatewise. Edge equality holds because each
labeling respects the order of the `y*` coordinates and treats equal coordinates
identically. Every minimizer must therefore use state 1 strictly below its
coordinate threshold and state 0 strictly above: the coefficient has strict
sign because `b_i>0`. The two displayed threshold labelings establish both
available states at equality.

For the original domain, clamp `y_i*` to `[-1,1]` and map the resulting scalar
through `(1+theta)/(1−theta)`, with endpoint values `0` and infinity. This gives
equal lower and upper thresholds at the remaining unknown vertices. Nontrivial
intervals reappear through the exact path-union formula above.

## 3. Published algorithm and stronger bound

Kolmogorov, Pock and Rolinek give an `O(k log k)` algorithm for convex
piecewise-quadratic unary terms on a tree in Section 4.2 of
[*Total Variation on a Tree*](https://doi.org/10.1137/15M1010257),
[author preprint, arXiv:1502.07770v3](https://arxiv.org/pdf/1502.07770).
Their Section 4.3 also discusses the binary parametric reduction and credits
Hochbaum. Here the unary terms are strictly convex quadratics with no
breakpoints, and the pairwise weights are one, so the Section 4.2 assumptions
apply directly to each component.

Using that published solver as an external ingredient gives the handwritten
deduction

\[
O\!\left(N+m\log(m+1)\right)
\]

arithmetic operations for **every original vertex's full marginal interval**:
linear-time pruning, unary-path contraction and fixed-state aggregation; one
quadratic TV solution per unknown component; then linear-time path and pendant
reconstruction. The sum of component costs is at most `O(k log(k+1))`.

Rational data give rational coordinates: within each connected component of
equal adjacent optimal coordinates, summing stationarity expresses the common
coordinate as an integer numerator divided by the positive sum of its `b_i`.
Boundary subgradients are `+1` or `−1`. This observation does not certify the
numerical accuracy of an arbitrary floating-point implementation of the
published solver; an exact implementation must preserve rational arithmetic
and comparisons. No bit-complexity bound is claimed.

## Remaining work

The missing work is implementation and formal integration of this faster
specialization: contract and record paths, implement or integrate the exact
quadratic TV solver, formalize the threshold/subgradient and path-union
arguments, and connect the resulting algorithm to the indexed input tree.
The supplied solver and Palomar targets continue to concern the manuscript's
quadratic message algorithm. This checkpoint closes the particular
handwritten path-marginal reconstruction issue mentioned in the manuscript's
stronger-machinery discussion; it does not expand that manuscript's formal
coverage.
