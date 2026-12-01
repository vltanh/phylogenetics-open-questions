# Exact recovery from a six-component BROOQS matrix: a six-contrast quadratic inverse

**Research addendum, November 30, 2026.** Status: **Partial** for question `brooqs.8`; **Claimed complete for positive six-component cycles with prescribed orientation**. Mathematical proofs and independent arithmetic checks are provided. Lean source is a draft, not kernel checked.

## Abstract and prior work

BROOQS (Arasti–Mirarab 2026, doi:10.64898/2026.08.31.748319) asks whether cycle parameters can be inferred from its compressed F-matrix. The companion five-cycle paper in this directory treats five components. Allman–Baños–Garrote-Lopez–Rhodes (2024, doi:10.1007/s11538-024-01339-4), Propositions 22 and 24, already prove numerical identifiability from **uncompressed quartet concordance factors**, not from F. BROOQS already supplies topological ordering and hybrid identification under its stated assumptions. Our claim concerns **global numerical inversion of compressed F for a six-component cycle**.

We assume the standard NMSC reduction to one lineage from each distinct component. Fix order `0,1,2,3,4,5`, hybrid component 0, inheritance probability `g` toward parent 1, and nonhybrid path-edge survivals `x1,x2,x3,x4` along 1–2–3–4–5. All five parameters lie strictly between zero and one. The two displayed parental trees place the hybrid component at path position 1 or 5, respectively. Every four-component quartet uses the standard tree CFs `(1-2t/3,t/3,t/3)`, where `t` is the product of the intervening survivals, mixed with probabilities `g` and `1-g`.

The compressed matrix has `F[i,i]=0` and `F[i,j]=Σ_{k<l,k,l∉{i,j}} CF(ij|kl)`. Its row sums equal `choose(5,3)=10`. Define cyclic second differences `Δ(i,j)=F[i,j+1]+F[i+1,j]-F[i,j]-F[i+1,j+1]` modulo 6, and abbreviate
`(A,B,C,D,E,J,G,H,I)=(Δ02,Δ03,Δ04,Δ13,Δ14,Δ15,Δ24,Δ25,Δ35)`. The letter J is used for the scalar contrast formerly denoted F* to avoid confusing it with the matrix F.

## Proposition 1: explicit six-cycle contrasts

Direct expansion of all fifteen quartets gives

```text
A = (1-g)(1-x2)(12+5*x3+3*x3*x4)/3
B = 4(1-g)(1-x3)(x2+x4+3)/3
C = (1-g)(1-x4)(12+5*x3+3*x2*x3)/3
D = g*x2*(1-x1)*(1-x3)/3
E = 0
J = g*(1-x1)*(12+5*x2+3*x2*x3)/3
G = (1-g)*x3*(1-x2)*(1-x4)/3
H = 4*g*(1-x2)*(x1+x3+3)/3
I = g*(1-x3)*(12+5*x2+3*x1*x2)/3
```

All eight nonzero contrasts are strictly positive. The independently implemented direct 15-quartet symbolic forward map is expanded against every formula, not assumed equivalent.

## Lemma 2: the strict common-order property of three contrasts

For `m>0` and `0<p,q,r<1`, set
`U=m(1-p)(12+5q+3qr)/3`,
`W=m(1-r)(12+5q+3pq)/3`, and
`T=mq(1-p)(1-r)/3`.
Suppose two parameter quadruples yield the same positive `(U,W,T)`. Then either they are identical, or all four coordinates `m,p,q,r` are strictly ordered in the same direction.

**Proof.** Elementary expansion yields
`q(1-p)/(2q+3)=4T/(W+3T)=:kp>0` and
`q(1-r)/(2q+3)=4T/(U+3T)=:kr>0`.
Consequently `p(q)=1-kp(2+3/q)` and `r(q)=1-kr(2+3/q)` are strictly increasing for positive q. Substitution into the T identity yields
`m(q)=3T*q/[kp*kr*(2q+3)^2]`.
For `0<q<q'<1`, the numerator of the difference between the two fractions `q'/(2q'+3)^2-q/(2q+3)^2` is
`(q'-q)(9-4qq')>0`. Thus m is also strictly increasing. Equal q gives equal p,r,m, and exchanging the points proves the reverse direction. □

The two halves of Proposition 1 share this exact form:
`(U,W,T)=(J,I,D)` at `(m,p,q,r)=(g,x1,x2,x3)`;
`(U,W,T)=(A,C,G)` at `(m,p,q,r)=(1-g,x2,x3,x4)`.

## Theorem 3: global injectivity from six contrasts

**For every point of the open stochastic domain, the six numbers `(A,C,D,J,G,I)` uniquely determine all five parameters `(g,x1,x2,x3,x4)`.** Hence the full compressed F matrix is globally injective in the prescribed orientation, with no exceptional positive parameter locus.

**Proof.** Suppose two parameter points give the same six contrasts. If the second x2 were larger, Lemma 2 applied to the left half `(J,I,D)` forces its x3 and g to be larger. Applying the same lemma to the right half `(A,C,G)` forces its `1-g` to be larger, a contradiction. The case of smaller x2 is symmetric. Thus x2 agrees. The left half then forces x1,x3,g to agree, and the right half forces x4 to agree. □

This proof does not require solving a polynomial or invoking generic Jacobian identifiability.

## Theorem 4: exact quadratic inverse

For six nonzero input contrasts define `R=J/D`, `S=C/G`, and `t=x2*x3`. Proposition 1 implies `R,S>17` and

```text
(R-5)*x2 = (R+3)*t+12
(S-5)*x3 = (S+3)*t+12
```

and therefore the **single quadratic equation**

```text
(R+3)(S+3)t^2
 + [12(R+S+6)-(R-5)(S-5)]t +144 =0.
```

For each of its at most two real roots, calculate

```text
x2 = ((R+3)*t+12)/(R-5)
x3 = ((S+3)*t+12)/(S-5)
x1 = (I/D-5-12/x2)/(I/D+3)
x4 = (A/G-5-12/x3)/(A/G+3)
g  = 3D/[x2*(1-x1)*(1-x3)]
h  = 3G/[x3*(1-x2)*(1-x4)].
```

Accept a candidate if every x_i and g are in (0,1), `h=1-g`, and the full fifteen-quartet forward matrix equals the supplied F. First reject matrices lacking symmetry, zero diagonal, row sum ten, the unique prescribed zero contrast `E=0`, and positive other contrasts. **For rational exact input, the calculator uses quadratic algebraic arithmetic and exact sign/equality checks**. For each matrix in the model, the original parameters pass all tests; conversely, a passing candidate is a positive stochastic preimage by construction. Theorem 3 proves **at most one** such candidate. Thus the test is necessary and sufficient within the stated exact population model.

## Proposition 5: the genuine two-root middle-edge ambiguity

For a valid pair `u=x2,v=x3`, Vieta's formula gives the other quadratic root

```text
t# = 9(1-u)(1-v)/[(2u+3)(2v+3)],
u# = 3(1-v)/(2v+3),  v# = 3(1-u)/(2u+3).
```

The scalar function `f(z)=3(1-z)/(2z+3)` is an involution on (0,1), so the two middle-edge candidates are both positive. It is the *complementary-inheritance condition together with the other contrasts*, not mere middle-edge positivity, that selects the unique valid parameter point. The two roots coincide only on the involution's fixed set. The independent checker intentionally tests a grid without such double roots.

## Algorithm and verification

The companion `code/six_cycle.py` implements the full 15-quartet forward matrix, six-contrast quadratic inversion, exact stochastic constraints, and final full-matrix reconstruction. `checks/verify_six_cycle.py` independently uses Python `fractions.Fraction`, enumerates all `5^5=3125` input parameter points with coordinates from `{1/8,1/4,1/2,3/4,7/8}`, verifies both algebraic roots and all contrasts, and checks the unique admissible reconstruction. The symbolic quartet-to-contrast identity was also verified separately with SymPy. Finite tests support, but cannot replace, the general proofs.

The Lean draft formalizes the **six-contrast algebraic model**, the half-chart identities and monotone uniqueness argument, and the quadratic relation. The NMSC graph-to-mixture reduction and full fifteen-quartet aggregation are treated as external model construction and checked symbolically, not asserted as a separately kernel-verified graph theorem. Source-level proof drafts have **not** been compiled or kernel checked; Comparator, NanoDa, human expert review, and external Palomar submission remain pending.

## Closure boundary and credits

This theorem resolves all four nonhybrid path survivals and inheritance for a **six-component** level-1 blob given its order and hybrid component; it applies to arbitrary attached taxon blocks with one sampled lineage per component. Incoming hybrid-edge lengths and other parameters absent from component-quartet laws are not identified. Arbitrary larger cycles, finite-sample order recovery, noisy F projection, uncertainty quantification, and a biological observation-model estimator remain open. The BROOQS spectral-ordering conjecture is **not** used or settled.

References: Arasti and Mirarab, *BROOQS*, bioRxiv 2026, doi:10.64898/2026.08.31.748319; Allman, Baños, Garrote-Lopez and Rhodes, *Identifiability of Level-1 Species Networks from Gene Tree Quartets*, Bull. Math. Biol. 86 (2024), doi:10.1007/s11538-024-01339-4. This is an AI-assisted research draft, not a claim of publication priority.