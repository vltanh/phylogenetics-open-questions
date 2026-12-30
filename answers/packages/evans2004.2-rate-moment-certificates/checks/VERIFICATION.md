# Verification record

## Source conventions

[Evans and Warnow](https://www.stat.berkeley.edu/users/evans/668.pdf) use a known root state, unit sister branches and a singleton branch of length one plus the internal length. The exponential argument of each transition is twice its physical length. The rate is common to all branches of a site. Averaging the root sign would remove odd moments of the observed signs and change the observation model.

Section 1 (author manuscript p. 5) asks how much of the law needed for inversion can be identified. Section 3 (pp. 7–9) gives the conditional likelihood, reports the referee observation on its surviving exponentials and constructs smooth parametric witnesses. The signed-product construction uses arbitrary finite positive rate laws to show why a finite list of moments cannot generally identify the inverse functional. The single-contrast envelope belongs to classical moment theory, including [Eckberg](https://doi.org/10.1287/moor.2.2.135).

## Mathematical checks

* Equal population tables identify the same side of the collision because each positive law has a strictly decreasing transform. The local ambiguity construction applies where all transform nodes are distinct.
* The signed grid annihilates raw moments by pairing strings at an unused coordinate in each monomial. The transform factors vanish exactly at their assigned roots. All weights start strictly positive, so a finite set of inequalities preserves positivity near the base arguments.
* The feature necessity argument first uses equal-edge tests. A common filler atom gives genuine probability laws and, with degree at least one, normalizes both means. The second moments approach one. Combining tests at arguments 6 and 4 leaves only the sister-pair transform and the supplied powers. The measure formulation includes finite laws as weighted Dirac measures.
* Positive rates make the variance test exact. The cap at one forces zero variance of the rate. Elsewhere, local observational equivalences force each identified edge statistic to be constant on each open side of the collision, by connectedness.
* With arbitrary supplied moments through a finite degree, mixing in a common finite law lets the transform at 8 vary while keeping the nodes at edge argument 6 fixed. At edge argument 4 the nodes reduce to 4 and 8. The resulting local equalities propagate along each mixture segment. Removing the common component by a limit uses only right continuity along mixtures and uniqueness of limits.
* With no auxiliary information, a nonconstant law gives a strict interior pair `z² < w < z` for `z = L(4)` and `w = L(8)`. Removing sufficiently little of the common component from these contrast values leaves another interior pair. An explicit finite law realizes it. This argument removes the need for a limit, while the point-mass indicator distinguishes the excluded boundary.
* For a prescribed inverse level and edge, a contrast argument outside the observed nodes can be chosen with the target strictly inside the attainable interval. A common mixture adjustment gives laws bracketing the target. Interpolation preserves their supplied moments and their joint table.
* The two-rate family has the prescribed exact second moment. At positive time and positive variance the ordinary Jensen inequality is strict. The size-biased inequality is strict at a positive upper extremizer candidate because the mean and the proposed second moment differ.

## Independent computation

[verify.py](verify.py) checks rational identities, Taylor enclosures, inverse bounds and endpoints. It perturbs the weights on both sides of the collision and verifies the full likelihood by summing the branch probabilities over the internal sign. The examples keep the raw moments through degree two and change the transform at argument 5. The checks compare tables along the mixture segment, reconstruct interior pairs, test the point-mass indicator and interpolate a prescribed inverse level at both a collision and a noncollision edge. Decimal arithmetic supplies high-precision regressions. The [endpoint routine](infer.py) scales the logarithm argument by a power of two and brackets each logarithm on the unit interval with rational Taylor bounds. The tests include a small positive contrast and a finite upper endpoint close to the threshold for unboundedness. The program has no formal refinement proof.

## Formal checks

The [map](../docs/FORMALIZATION.md) links the manuscript to the declarations. The axiom audit restricts the proof library and Solution to `propext`, `Classical.choice` and `Quot.sound`. Intentional proof placeholders belong to the independent Challenge. The Comparator checks exported proofs with Lean, verified Con-Ron and NanoDa. The manuscript route check compares numbered dependencies with the declaration audit.
