# Pseudocaterpillar checkpoint resolved by a cubic inverse

The earlier PR #13 left the pseudocaterpillar half of `allman2011-clades.8`
open. Its finite coalescent table spans eleven dimensions in twelve monomial
coordinates. The missing direction prevents a linear inverse for all branch
parameters. The earlier checkpoint recovered `z` only when `x != y`, through
`(xz-yz)/(x-y)`, and explicitly lacked the necessary saturation argument.

This revision removes that gap. A cubic polynomial in the observable linear
clade coordinates recovers `z` **identically**, with no localization. Its
coefficient in one observable (`g = xyz^3 - 18z`) is the nonzero constant
`-1/30`. Replacing that coordinate by the cubic therefore is a polynomial
automorphism. In the new coordinates, five quadratic and two quartic graph
relations generate the complete ordinary ideal. All ten coordinate residuals
have explicit membership certificates.

The full argument is in Sections 6–7 of `docs/paper.pdf`, with source-reviewed
uncompiled proofs in `lean/CladeIdeal/PseudoModel.lean` and `PseudoKernel.lean`.
The unchanged caterpillar proof from PR #13 and the new pseudocaterpillar
proof together answer both explicit-table ideal questions.

## Source audit

The original question appears in Allman, Degnan and Rhodes (2011), Appendix B,
page 105: <https://doi.org/10.1016/j.jtbi.2011.08.006>.
The author's posted full text is
<https://jarhodesuaf.github.io/papers/YJTBI6577Clades.pdf>.
The authors report that elimination did not terminate for either shape, and
that pseudocaterpillar computations found relations through degree six.
Their suggestion that quadratic generators suffice concerns the caterpillar.

Later split-invariant work concerns a different, unrooted summary:
<https://doi.org/10.1007/s11538-017-0363-5>.
The present ideal is for full rooted **clade marginals**, not split
probabilities or unrooted gene-tree frequencies. Targeted searches for a later
complete pseudocaterpillar clade ideal found no such result in the consulted
primary sources; this is a novelty check, not a guarantee of priority.

## Established and remaining

- Established against the explicit probability table: full ordinary ideal,
  seven nonlinear generators after the affine reconstruction, primality,
  rational open-cube semantics, and polynomial recovery of all three parameters.
- Exact independent checks: all 25 clade probabilities, affine coordinates,
  cubic inverse, chart automorphism and graph residual identities.
- Not established here: minimum generator degrees, a reduced Gröbner basis,
  global parameter identification for arbitrary species trees, or statistical
  performance with estimated/noisy gene trees.
- Pending validation: Lean compilation, executed axiom audit, Comparator and
  NanoDa on the new pseudocaterpillar modules. No external submission is made.
