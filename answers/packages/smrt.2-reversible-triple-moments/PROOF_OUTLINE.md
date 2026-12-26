# Exact scope and proof for independent audit

Question: `smrt.2`, DeGiorgio and Degnan (2010), Discussion, Summary, p. 566.
This draft gives the complete three-taxon spectrum for a stationary finite-state
reversible generator, with deterministic terminal exposures and separate constant
scalar clocks in the internal and root populations. It does not
claim the first general coalescent likelihood machinery or solve SMRT-ML consistency.

## Final general result

The final manuscript and `theorem-map.json` are the authoritative statement
inventory. The general result allows terminal exposures `A,B,C`, internal/root
mutation multipliers `r,t`, internal/root coalescence rates `a,b`, and internode
duration `h`. With `R(z)=b/(b+2tz)`, its bracket is

    a R(z) exp(-r z h) H(a+r(x+y-z),h)
    + exp(-(a+r(x+y))h) b/(3b+t(x+y+z)) [R(x)+R(y)+R(z)],

multiplied by `c_ijk exp(-Ax-By-Cz)`. The stable evaluator uses the equivalent
symmetric bridge `D(a+r(x+y),rz;h)` in the first term. All 15 numbered-result
targets have independent matching Challenge/Solution signatures. The 190-pattern
independent genealogy-quadrature check passes. The pinned build and both Comparator kernels passed all 15 targets.

## Common-clock specialization and original derivation

The species topology is `((A,B),C)`. The AB population has duration `h >= 0`,
pair-coalescence rate `a > 0`, and mutation generator `r Q`, `r >= 0`.
The ancestral root population has pair rate `b > 0` and generator `t Q`, `t >= 0`.
The three terminal mutation exposures are `A,B,C >= 0` (C extends to the species
root). The common irreducible reversible generator Q has stationary distribution
pi and a complete real orthonormal basis phi_i in L2(pi), with eigenvalues -lambda_i.
Write x=lambda_i, y=lambda_j, z=lambda_k and

    c_ijk = sum_v pi(v) phi_i(v) phi_j(v) phi_k(v),
    R(z) = b/(b+2 t z),
    H(q,h) = integral_0^h exp(-q u) du
           = h if q=0; otherwise (1-exp(-q h))/q.

The moment of the observed states is exactly

    M_ijk = c_ijk exp(-A x-B y-C z) *
      [a R(z) exp(-r z h) H(a+r(x+y-z),h)
       + exp(-(a+r(x+y))h) * b/(3b+t(x+y+z)) * (R(x)+R(y)+R(z))].

Every site-pattern probability is recovered by

    p(abc) = pi(a) pi(b) pi(c) *
             sum_ijk phi_i(a) phi_j(b) phi_k(c) M_ijk.

No inequality x+y>=z is assumed. H handles zero and negative arguments.
The root denominators are positive for nonnegative eigenvalues and b>0.
Finite mixtures of rate categories average this complete formula componentwise.

## Proof

1. For a gene tree `((A,B),C)` with pendant exposures alpha,beta,gamma and
   internal exposure epsilon, conditioning at its two internal vertices and
   detailed balance give

       E[phi_i(A)phi_j(B)phi_k(C)]
         = c_ijk exp[-x alpha-y beta-z(gamma+epsilon)].

   This is proved from actual finite transition-kernel sums in
   `lean/ReversibleTriples/Spectral.lean`, not assumed as a probability formula.

2. If AB coalesces at u<h, its density is a exp(-a u). The remaining pair
   coalesces after a root waiting time w of density b exp(-b w).
   The gene exposures are alpha=A+r u, beta=B+r u,
   gamma=C+t w, epsilon=r(h-u)+t w. Integrating w gives R(z); integrating
   u gives the first bracketed term. Both genuine integrals and their evaluation
   are in `Integrals.lean` and the `earlyHistory` definition.

3. If AB survives to the root, probability exp(-a h), its two terminal exposures
   increase by r h. For any specified first pair above the root, the first
   waiting-time density is b exp(-3b u), and the final waiting-time density is
   b exp(-b w). The total first-waiting spectral rate is t(x+y+z); the
   final two-lineage rate is 2t times the outgroup eigenvalue. Sum the three
   designated-pair contributions. These are the `lateHistory` integrals.

4. Completeness of the finite basis inverts the tensor transform. The Lean
   theorem states the explicit completeness finite sum; for an orthonormal
   eigenbasis its dual entries are pi(a)phi_i(a). No statistical estimator or
   identifiability conclusion is inferred from this inversion.

## Boundaries of the formal draft

The library proves finite Markov-kernel contraction, actual real integral
identities, and finite tensor inversion. The MSC is specified by the standard
four coalescent-history integrals; construction of a stochastic-process measure
and the finite-dimensional spectral theorem for a supplied reversible generator
are background, not re-formalized. No extra axioms or assumed integral identities
are introduced. The scope of the pinned build and axiom audit is recorded in the verification metadata.

## Literature distinction

Chifman--Kubatko (2014/2015) already developed general site-pattern/coalescent
analysis, including explicit JC quartets. Richards--Kubatko (2022) treated
relaxed-clock JC quartets. SNAPP (2012) integrates all gene trees for biallelic
markers. Lohse--Harrison--Barton (2011) introduced general generating-function
coalescent likelihood machinery. This draft offers a compact, fully evaluated
reversible triple spectrum with explicit resonance and population-clock handling,
and a reproducible evaluator. Historical novelty beyond this presentation and
formal proof package is not asserted.
