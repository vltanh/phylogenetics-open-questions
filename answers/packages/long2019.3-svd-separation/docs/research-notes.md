# Optional next strengthening

This note records an **unimplemented extension**. It is outside the manuscript's
numbered results and the certified Palomar obligations.

The current explicit collision witness is a Jukes–Cantor clock star. A natural
resolved-quartet replacement, using the same kernel `jc`, is

\[
p_{b,c}(i,j,k,l)=\frac14\sum_{r,t=0}^{3}
 K_c(r,t)K_b(r,i)K_b(r,j)K_b(t,k)K_b(t,l),
\qquad 0<b,c<1.
\]

The intended formal proof follows the existing star proof: normalize the two
right-hand leaves, use the row sum of `K_c`, and then normalize the left-hand
leaves. The pair marginal at the first two leaves should reduce to the same
finite Gram expression as `jcStar_pair`; its contrast should therefore be
`b²`. Applying the already verified general recoding theorem would then give
the same spectral collision and `b²/2` distance bound for this resolved witness.

No theorem about this construction is included in the current Lean project.
In particular, the package does not certify full rank of its wrong-split
flattenings or a quantitative lower bound for their rank-ten residuals.
Those statements would require an additional matrix argument.

The principal open target remains quantitative wrong-split separation for a
specified nondegenerate multispecies-coalescent parameter region. Neither
this proposed substitution-tree example nor the current star witness is
being identified with a positive-population-size coalescent distribution.
