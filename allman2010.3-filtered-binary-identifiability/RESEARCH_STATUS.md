# Research status

## Complete mathematical route, current verification pending

The extension now has proof sources for the entire positive exceptional union `a=b OR d=e` on the known five-leaf topology. Identifiability compares against every positive seven-edge parameter; equalities of competing cherries are derived from the observations. On the left-equal stratum the classification is

\[
\text{identifiable}\quad\Longleftrightarrow\quad
d\ne e\ \text{and}\ au(1+c^2)\ne c(1+a^2).
\]

The reflected criterion covers the right-equal stratum. The determinant `k+delta*s` of two observable linear equations gives an exact rational inverse when nonzero. At zero determinant, the explicit coordinate chart describes the complete fiber, with a nonconstant local interval through every interior point.

The actual hidden-state formulas, positive realization, compatibility equation, determinant factor, local family and stochastic reflection have received an independent mathematical audit by another AI agent. The ten-target independent Challenge includes both the earlier five results and the new probability, inverse, complete-fiber, singular-family and union-classification statements.

All sixteen reconstructed modules now compile locally, including the independent Challenge and Solution, and the 41-declaration selected axiom audit passes using only standard allowed axioms. Fresh CI namespace auditing and clean Comparator acceptance remain pending. The original double-equal snapshot passed Lean, both axiom audits, the clean Comparator and Nanoda. [VERIFICATION.md](checks/VERIFICATION.md) records the exact status.

## Practical exact inverse

`infer_parameters.py` implements the complete coordinate inverse in either orientation using exact rational arithmetic. It returns exact squared fidelities in the unique case and the full rational-coordinate curve plus feasibility in the singular case. It can evaluate a proposed scalar. A singular algebraic curve is not asserted to contain a positive point until feasibility is established.

`checks/test_inference.py` directly enumerates the three hidden states and passes 192 positive reconstruction cases, eight single-equal singular fibers, a double-equal fiber and rejection cases. The old 243-model checker is retained. This tests the Python program independently; it is not a formal proof of that implementation.

## Deferred strengthening: affine feasibility and one global interval

This algebra was independently audited but is **not included in the current theorem claims or Palomar targets**. The accepted target remains the complete semialgebraic domain plus a proved local interval.

For fixed data `r,s,t,h,delta,k`, write `D=delta`, `K=k` and `w=(h+r*z)/s`. In addition to `z>1,w>1`, the proposed affine tests for an already compatible chart point are

\[
z>s,\qquad w>r-D,\qquad w>r+D,
\]
\[
rz+sw>rs+t+K-sD,
\]
\[
(t+h+K+sD)z>s(t+K)+w-r+D,
\]
\[
(t+K-h)w+\bigl(D(r+D)-1\bigr)z+s>(r+D)(t+K),
\]
\[
(1-D)w>r,\qquad (1+D)w>r.
\]

These are the positivity tests for `A,C,F` and the numerators of `B-AC`, `xC-AB`, `yA-BF`, `F-yC` and `C-yF` after clearing positive denominators. The first branch inequality forces `B>0`; compatibility then gives `E>0`. The corresponding denominators for the c/u/v faces are

\[
(w+1)(z+1),\quad(w+1)(z+1)^2,\quad(w+1)^2(z+1).
\]

At zero determinant, compatibility already holds along the entire chart wherever its denominators are nonzero. Substituting affine `w(z)` turns all ten strict conditions into affine inequalities in `z`. This suggests one global open interval and an exact rational-endpoint algorithm for rational observations. To promote this strengthening, formalize the exact equivalence, then order convexity/open-set or endpoint characterization, and update the CLI/paper/Challenge together. The current CLI deliberately returns the full semialgebraic conditions and makes no global-interval or endpoint claim for the general single-equal case.

Another useful physical reformulation is that the critical value
\[
u=\frac{c(1+a^2)}{a(1+c^2)}
\]
lies in `(0,1)` exactly when `c<a`, using
\[
u-1=\frac{(a-c)(ac-1)}{a(1+c^2)}.
\]
This equivalence has been checked algebraically but is not a separate formal theorem in the current package.

## Remaining scope

The published Corollary 17 covers the both-unequal complement; our new formal classification explicitly assumes the exceptional union. Re-formalizing the published complement is optional and separate.

A fixed rooted molecular-clock submodel, unknown topology, boundary or nonpositive fidelities, and finite-sample or numerical-conditioning guarantees remain outside the current result. The existing indistinguishable alternatives need not preserve an additional clock constraint. Publication priority and human mathematical review remain unestablished.
