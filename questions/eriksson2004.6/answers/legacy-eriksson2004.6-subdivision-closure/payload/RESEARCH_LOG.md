# Research and scope record

Question: `eriksson2004.6`. Scope: probability approximation by one binary
stochastic transition matrix, positive integer edge subdivision lengths,
new degree-two vertices marginalized, original root distribution fixed.
The ISSAC source relaxes stochastic row sums for algebraic invariants; that
different parameter space is not silently included in this result.

Write

`K_p(t) = [[1-p+pt, p(1-t)], [(1-p)(1-t), p+(1-p)t]]`.

Its determinant is `t`; `K_p(s) K_p(t) = K_p(st)`. For a normalized parameter
`p∈[0,1]`, it is stochastic exactly when `t≤1`, `p(1-t)≤1`,
`(1-p)(1-t)≤1` (with `t≥-1` redundant).
Every binary stochastic matrix has this form; identity permits any p.

## Exact uniform family approximation criterion

A family of binary stochastic matrices on any index set can be approximated uniformly
well by powers `A^{m_e}` of a common binary stochastic A, with every `m_e≥1`,
if and only if it has a common representation `M_e=K_p(t_e)` and at least one
of the following holds:

1. Every `t_e∈[0,1]`.
2. `p=1/2` and every `t_e∈[-1,1]`.
3. One admissible `λ∈(-1,0)` satisfies, for every e,
   `t_e=0` or `t_e=λ^{m_e}` for a positive integer `m_e`.

Necessity: choose approximating bases `K_{p_n}(λ_n)` and extract a common
subsequence with `(p_n,λ_n)→(p,λ)` in the compact parameter rectangle. The
target determinants are the limits of `λ_n^{m_{e,n}}`. If any target determinant
is negative, then λ<0. If λ=-1, admissibility forces p=1/2. Otherwise |λ|<1,
and every nonzero limiting power comes from a bounded exponent. A further
constant-exponent subsequence proves it is an exact positive integer power
of λ. Finite families are enough for the intended tree application; the
coordinate argument itself does not require simultaneous exponent subsequences.

Sufficiency: for case1, geometric grids `r^m`, r↗1, approximate every number
in[0,1] with positive exponents. The largest adjacent gap is ≤1-r. For case2,
use base -r, choosing even/odd exponents to match signs; the largest parity-grid
gap tends to0 as r↗1. In case3, retain exponents of nonzero coordinates and
send exponents for zero coordinates to infinity.

## Tree transfer

Summing labels along a subdivided edge gives the literal matrix power. Across
the tree, marginalization is the independent composition of these path sums.
For common root distribution, total variation between full tree distributions
is at most the sum, over edges, of the maximum row total-variation discrepancy.
Binary row total variation equals the difference of the corresponding
off-diagonal entries. Thus ε/(|E|+1) accuracy per edge gives tree accuracy ε,
also after further leaf marginalization.

If every parent state has positive marginal probability in a target fully
observed tree distribution, edge kernels are recovered from the parent-child
marginals by conditioning. Consequently full-distribution approximation is
equivalent to the matrix-tuple criterion. No necessity claim is made after
hiding original branching nodes, or at zero parent-state marginals.

## Strict obstruction beyond commutation

Take p=1/3 and two target determinants -1/4 and +1/2. The two positive
stochastic matrices commute and share a stationary law, but cannot lie in
case1 or2. In case3 admissibility forces |λ|≤1/2, and a positive power of
negative λ needs exponent at least2, so its magnitude is at most1/4.
They therefore cannot be approximated by
common powers. This works on the two-edge rooted star with uniform root.

## Exploratory rational decision procedure — not claimed

In the asymmetric negative case let ρ=min(p/(1-p),(1-p)/p)<1, with endpoints
treated separately. Pick a negative rational target determinant -a. A candidate
base must be `λ=-a^{1/m}` for an odd positive integer m satisfying `a≤ρ^m`.
Only finitely many m satisfy this. For each other nonzero determinant t,
test for a positive integer n of its sign parity with `|t|^m=a^n`; this is a
finite rational-power search because a∈(0,1). No polynomial-time or factoring claim is intended. This route was not
formalized or included among the paper's results; the completed contribution
is the exact closure characterization and constructive approximation.

## Sources and screening

- Eriksson, ISSAC2004, introduction:
  https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf
- Eriksson, RECOMB2004 abstract: indexed passage explicitly describes
  subdivision as discrete approximation of a continuous Markov model:
  https://compbio.berkeley.edu/people/dek/recomb2004/abstracts.pdf
  (direct PDF fetch502 during this session; indexed passage only).
- Baake–Sumner2024, Theorem2.4 credits Kendall's classic single-matrix binary
  embeddability theorem; it does not supply this simultaneous discrete-power
  closure classification:
  https://doi.org/10.1007/s00285-024-02112-w
- Parent duplicate refresh: 213 all-state PRs, 228 remote heads; no .6 mention.
- .1/.2 were previously explored and are excluded; .3/.4/.5 already worked.

The common positive-semigroup ingredient is classical and will be credited.
The intended contribution is the complete simultaneous closure (including
the asymmetric negative discrete locus and symmetric parity boundary), its
explicit constructive approximation, and the precise phylogenetic consequence.
