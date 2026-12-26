# Research status

## Verified exceptional-union classification

The verified extension proves the classification of the entire positive exceptional union `a=b OR d=e` on the known five-leaf topology. Identifiability compares against every positive seven-edge parameter; equalities of competing cherries are derived from the observations. On the left-equal stratum the classification is

\[
\text{identifiable}\quad\Longleftrightarrow\quad
d\ne e\ \text{and}\ au(1+c^2)\ne c(1+a^2).
\]

The reflected criterion covers the right-equal stratum. The determinant `k+delta*s` of two observable linear equations gives an exact rational inverse when nonzero. At zero determinant, the explicit coordinate chart describes the complete fiber, with a nonconstant local interval through every interior point.

The actual hidden-state formulas, positive realization, compatibility equation, determinant factor, local family and stochastic reflection have received an independent mathematical audit by another AI agent. The twelve-target independent Challenge includes both the earlier five results and the new probability, inverse, complete-fiber, singular-family, union-classification, exact affine-domain and interpolation statements.

All nineteen modules compile. The **392-declaration namespace audit**, **53-declaration selected audit** and **twelve-target fresh-copy Comparator** pass in [CI job 141408100739](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649924/job/141408100739), including both Nanoda and Lean kernels. The permitted axioms are only `propext`, `Classical.choice` and `Quot.sound`. [VERIFICATION.md](checks/VERIFICATION.md) records the exact accepted source and retains the earlier double-equal acceptance separately.

## Practical exact inverse

`infer_parameters.py` implements the complete coordinate inverse in either orientation using exact rational arithmetic. It returns exact squared fidelities in the unique case and the full rational-coordinate curve over an exact open parameter interval in the singular case. Strict rational bounds, zero-slope consistency and a feasible witness resolve nonemptiness. The witness is checked against the original nonlinear domain and observation, and a proposed scalar can also be evaluated.

`checks/test_inference.py` directly enumerates the three hidden states and passes 192 positive reconstruction cases, eight single-equal singular fibers, a double-equal fiber and rejection cases. The old 243-model checker is retained. This tests the Python program independently; it is not a formal proof of that implementation.

## Completed strengthening: affine feasibility and one global interval

This strengthening is now formalized in `SingleDomain.lean`, included as Theorem 3.4 of the paper, and covered by two additional independent Palomar targets. The module and wrappers compile, and the two independent targets pass the final fresh-copy Comparator with both kernels.

For fixed data `r,s,t,h,delta,k`, write `D=delta`, `K=k` and `w=(h+r*z)/s`. In addition to `z>1,w>1`, the exact affine tests for an already compatible chart point are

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

At zero determinant, compatibility already holds along the entire chart wherever its denominators are nonzero. Substituting affine `w(z)` turns all ten strict conditions into affine inequalities in `z`. Lean now proves the exact equivalence, openness, order connectedness, nonemptiness, interpolation and slope-sign bounds. Thus the entire feasible set is one nonempty open interval. The CLI computes all finite endpoints with exact rational arithmetic for rational observations and returns a feasible witness, or certifies emptiness for inconsistent input.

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

The original article also permits positive-entry discrete-time matrices without diagonal dominance. Their negative-fidelity extension remains outside our positive finite continuous-time classification. A fixed rooted molecular-clock submodel, unknown topology, boundary or nonpositive fidelities, and finite-sample or numerical-conditioning guarantees remain outside the current result. The existing indistinguishable alternatives need not preserve an additional clock constraint. Publication priority and human mathematical review remain unestablished.
