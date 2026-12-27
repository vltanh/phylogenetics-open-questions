# Validating Neighbor-Net splits after order selection

**Claimed. AI reviewed and Lean verified.** [Bryant and Moulton, Discussion p. 263](https://doi.org/10.1093/molbev/msh018) ask how to validate a Neighbor-Net splits graph under its planarity constraint. Here the inferential object is the labelled weighted split system. The population target is a symmetric zero-diagonal array of pair distances. Give a simultaneous bound $\epsilon$ on the error in its estimated entries with failure probability at most $\alpha$.

The [paper](docs/paper.pdf) gives joint error control at level $\alpha$ even when the observations determine the order and which features to report. A named split has a score computed from the original distances. A fitted weight instead estimates its weight in the best ordinary nonnegative least-squares approximation for this order. Both have simultaneous intervals. An exact tree can have a wrong-order fit with crossing positive splits, so interpreting the graph requires keeping those targets separate.

| Question | Evidence |
| --- | --- |
| Does the order fit? | A signed coordinate below $-2\epsilon$ or a certified residual above the allowed loss rules out this order. |
| Does a named split carry signal? | Its isolation score above $2\epsilon$ certifies a positive population score. In a mixture of tree distances with a common circular order this means positive average split length. |
| Is a fitted split supported? | Intervals for the population projection use the size of the pairwise error and a checked optimization gap for the supplied graph. |
| Can the distances be explained by one tree? | A quartet gap above $4\epsilon$ or a triangle violation above $3\epsilon$ rejects. The violation alone does not identify a reticulation. |

For fixed taxa and population distances the support and test decisions are consistent if the radii shrink with vanishing coverage failure. This includes recovery of the population projection in a misspecified order. For the quick witness test alone, power requires a compatible order and sufficient signal. The [proof map](docs/FORMALIZATION.md) gives the exact conditions.

## Example

Run from this package using Python 3.10 or later. Positions start at zero. A key `(i, j)` with `i < j` denotes the split with side `i+1` through `j`, inclusive. The example uses an exact quartet matrix in the reported order. The assumed radius is $1/4$.

```python
from fractions import Fraction
import sys
sys.path.insert(0, "code")
from validate_order import validate_graph, isolation, global_checks, passing_orders

d = [[0, 3, 7, 4], [3, 0, 4, 7], [7, 4, 0, 3], [4, 7, 3, 0]]
epsilon = Fraction(1, 4)
graph = validate_graph(d, epsilon, {(0, 2): 3, (1, 3): 4})
assert not graph.signed.order_failures and not graph.rejects_residual
assert graph.dual_gap == 0 and graph.interval((0, 2))[0] > 0
assert isolation(d, {1, 2}) == 3
assert graph.signed.gap == 6 and graph.signed.rejects_additivity
assert global_checks(d, epsilon).rejects_tree
assert list(passing_orders(d, epsilon)) == [(0, 1, 2, 3)]
```

The [implementation](code/validate_order.py) checks any nonnegative trial graph, treating absent weights as zero. `validate` alone runs the signed screen and an $O(n^2\log n)$ strongest-crossing search. `passing_orders` is exhaustive up to rotation and reversal. `bounded_radius(n, observations, bound, alpha)` uses independent identically distributed matrices with entries in $[0,\mathrm{bound}]$. Dependence among pairs within a replicate is allowed.

- [TeX manuscript](docs/paper.tex), [scope and checks](docs/REPORT.md) and [credits](docs/CREDITS.md)
- [Lean library](lean/CircularValidation.lean), [Challenge](lean/palomar/CircularValidation/Challenge.lean), [Solution](lean/palomar/CircularValidation/Solution.lean) and [Comparator targets](lean/palomar/CircularValidation/comparator.json)
- [Verification](VERIFICATION.md), [source archive](palomar-source.zip) and [checksum](palomar-source.zip.sha256)
