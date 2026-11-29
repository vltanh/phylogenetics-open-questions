# Research status and unfinished extension

## Verified deliverable

The manuscript and Lean package establish the complete positive fiber on the known five-leaf topology for data generated with **both equal cherries**. The result allows every strictly interior choice of the five free fidelities and compares against all strictly interior seven-edge competitors. `symmetry_preserved` and `generic_exact_fiber` exclude competitors outside the double-equal locus.

All nine modules, including the root import module, five-theorem Solution and independent Challenge, compile with Lean `v4.37.0-rc1`. CI passed the 201-declaration namespace audit, the separate 18-declaration principal-result audit, statement/definition checks, exact rational checks, and the fresh-copy Comparator with acceptance by both Nanoda and Lean's default kernel. Only `propext`, `Classical.choice` and `Quot.sound` occur in the audited dependencies. Challenge placeholders are intentional. The [verification record](checks/VERIFICATION.md) identifies the exact passing source and job. The rational checker supplements the proofs; it is not their basis.

The exactly-one-equal-cherry classification below is **research work, not a theorem claimed by the manuscript or included in the Palomar submission**. Its algebraic derivation is recorded so work can resume without rediscovery. It still needs a full formal proof and an independent review of its scope.

## Exactly one equal cherry: proposed route

Keep the known topology with cherries `{1,2}` and `{4,5}`. Write the pendant fidelities as `a,a,c,d,e` and the internal fidelities as `u,v`, all in `(0,1)`, with `d ≠ e`. The reflected case exchanges the cherries.

Use seven product coordinates with one relation:

\[
x=a^2,\quad y=de,\quad A=auc,\quad
B_d=auvd,\quad B_e=auve,\quad C_d=cvd,\quad C_e=cve,
\qquad B_dC_e=B_eC_d.
\]

Let `W_ij=32 p_ij` denote unconditioned minority-pair weights and put

\[
D_0=(1-x)(1-y)>0.
\]

This denominator is itself observable up to the common normalization, since

\[
D_0=(W_{14}+W_{15})/2=(W_{24}+W_{25})/2.
\]

Define six ratios:

\[
\rho=W_{13}/D_0,\qquad
\sigma=(W_{34}+W_{35})/(2D_0),\qquad
\tau=(W_{12}+W_{45})/(2D_0),
\]
\[
\eta=(W_{12}-W_{45})/(2D_0),\qquad
\delta=(W_{15}-W_{14})/(2D_0),\qquad
\kappa=(W_{34}-W_{35})/(2D_0).
\]

All six are recoverable from filtered probabilities by the same ratios. Positivity gives `ρ,σ>0`, and `d ≠ e` gives `δ ≠ 0`.

### Derived algebraic identities, not yet Lean-verified

Set `X=(1+x)/(1-x)` and `Y=(1+y)/(1-y)`. Expanding the same hidden-state sum used in the verified package gives

\[
\begin{aligned}
W_{12}&=(1+x)(1+y)-2A(1+y)+(C_d+C_e)(1+x)-2(B_d+B_e),\\
W_{45}&=(1+x)(1+y)+2A(1+y)-(C_d+C_e)(1+x)-2(B_d+B_e),\\
W_{13}=W_{23}&=(1-x)(1+y-C_d-C_e),\\
W_{14}=W_{24}&=(1-x)(1-y-C_d+C_e),\\
W_{15}=W_{25}&=(1-x)(1-y+C_d-C_e),\\
W_{34}&=(1+x)(1-y)-2A(1-y)+(1+x)(C_d-C_e)-2(B_d-B_e),\\
W_{35}&=(1+x)(1-y)-2A(1-y)-(1+x)(C_d-C_e)+2(B_d-B_e).
\end{aligned}
\]

Solving the ratio definitions gives

\[
A=\frac{X-\sigma}{X+1},\qquad
C_d=\frac{Y-\rho+\delta}{Y+1},\qquad
C_e=\frac{Y-\rho-\delta}{Y+1},
\]
\[
B_d=\frac{XY-\tau+\delta X-\kappa}{(X+1)(Y+1)},\qquad
B_e=\frac{XY-\tau-\delta X+\kappa}{(X+1)(Y+1)}.
\]

The remaining equations are linear in `X,Y`:

\[
\eta=\sigma Y-\rho X,
\qquad
\delta\rho X+\kappa Y=\kappa\rho+\delta\tau.
\]

The second equation is exactly the product-coordinate relation `B_d C_e=B_e C_d` after clearing positive denominators. Their determinant, up to sign, is

\[
\rho(\kappa+\delta\sigma).
\]

At nonzero determinant the proposed reconstruction is

\[
X=\frac{\sigma(\kappa\rho+\delta\tau)-\kappa\eta}
         {\rho(\kappa+\delta\sigma)},\qquad
Y=\frac{\eta+\rho X}{\sigma}.
\]

At zero determinant, consistency at an original model point should make the second linear equation redundant. Substituting `Y=(η+ρX)/σ` then proposes a one-parameter fiber.

The degeneracy can also be written directly in edge fidelities:

\[
\kappa+\delta\sigma
=\frac{2\delta}{1-a^2}\left(1+a^2-au(c+c^{-1})\right).
\]

Because `δ ≠ 0`, zero determinant is equivalent to

\[
au=\frac{c(1+a^2)}{1+c^2}.
\]

For fixed `a,c∈(0,1)`, this value gives `u∈(0,1)` exactly when `c<a`. Thus the proposed exceptional locus is nonempty and lies strictly inside the positive model.

### Proposed positive coordinate correspondence

The candidate inverse is

\[
a=\sqrt{x},\quad c=\sqrt{AC_d/B_d},\quad
 d=\sqrt{yC_d/C_e},\quad e=\sqrt{yC_e/C_d},
\]
\[
u=\sqrt{AB_d/(xC_d)},\qquad
v=\sqrt{B_dC_e/(yA)}.
\]

A proposed exact domain is

\[
0<x,y<1,\quad A,B_d,B_e,C_d,C_e>0,\quad B_dC_e=B_eC_d,
\]
\[
AC_d<B_d,\quad AB_d<xC_d,\quad B_dC_e<yA,
\quad yC_d<C_e,\quad yC_e<C_d.
\]

These conditions make every displayed radicand lie in `(0,1)`. Conversely an original edge point satisfies them by substitution. Recovering all seven product coordinates uses positivity and `B_dC_e=B_eC_d`.

## Candidate classification and remaining work

The derivation suggests that a strictly interior point with exactly one equal cherry is identifiable among positive seven-edge competitors **if and only if** `κ+δσ ≠ 0`. At zero determinant, continuity of the inverse formulas and strict inequalities should give a nonconstant interval through every such point. This is a candidate extension, not a verified result in this branch.

To promote it to a theorem:

1. Formalize the seven-coordinate domain and prove both directions of the positive correspondence.
2. Verify every single-equal weight formula against `genericMass` and prove that all six ratios are observable.
3. Prove the two linear equations, the reconstruction at nonzero determinant, and complete fiber equivalence at zero determinant.
4. Prove strict admissibility persists on that degenerate curve, including `d ≠ e`, and prove distinct scalar parameters produce distinct edge points.
5. Apply the already verified `symmetry_preserved` theorem to exclude unrestricted competitors in other cherry-equality strata.
6. Formalize the cherry-exchange relabeling to cover the right-only equality case.
7. Update the paper, Challenge, Solution and Comparator together, then repeat kernel and statement-alignment checks.

The separately imposed rooted molecular-clock model, unknown topology and boundary fidelities remain outside both the verified deliverable and this proposed extension. No claim of priority for the unfinished extension has been established.
