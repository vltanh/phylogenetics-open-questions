# Cherry exchanges and shared splits for unrooted agreement forests

For arbitrary unrooted binary trees on the same labels a draft gives an $O^*((1+\sqrt{3})^k)$ algorithm for maximum agreement forest with cut budget $k$. It transfers the nearest-singleton exchange from caterpillar branching to an exposed position in a general tree. A marker handles common splits, and equal residual tree pairs share a recursive call.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/kelk2023.5.json) · [Published bound](../kelk2023.5-general-branching/README.md)

## Solver

```python
from trees import parse
from solve import minimum

a = parse(((0, 1), (2, 3)))
b = parse(((0, 2), (1, 3)))
assert minimum(a, b, 1) == 1
```

[Tree terms](trees.py) use a binary parenthesization with distinct integer labels and the top root suppressed. The [solver](solve.py) returns the minimum cut count or `math.inf` if the supplied budget is insufficient. Omitting the budget uses the singleton partition as an upper bound. Add one for the minimum component count.

Run `python3 -B check.py` for the [tests](check.py). [Direct enumeration](direct.py) groups labels by the sides of deleted edges and compares quartet restrictions. The tests include minimum budgets and their infeasible predecessors, different attachment orders on a common split, and overlap costs on interleaved caterpillars.

## Proof map

Lean proves pendant separation in a binary hierarchy, the overlap charge bound under the stated tree and sharing implications, the marker formula from restriction and gluing inequalities, the local exchange and compulsory separation tests and the branching inequalities. The manuscript derives the graph hypotheses, establishes branch coverage and analyzes the recursive execution. The solver is separate.

[Definitions](lean/CherryCuts/Defs.lean) index a separation direction by a Boolean. Retention indices 0, 1 and 2 denote its own arm, the other overlapping arm and the remaining arm. A paid position needs a full recursive call after a single separating cut. [Fork](lean/CherryCuts/Fork.lean) and [Overlap](lean/CherryCuts/Overlap.lean) derive the bound on paid positions. [Marker](lean/CherryCuts/Marker.lean) treats split costs, [Bounds](lean/CherryCuts/Bounds.lean) gives the exact rate inequalities and [Paths](lean/CherryCuts/Paths.lean) includes the exchange and cut tests.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/CherryCuts/Solution.lean). The [Challenge](lean/palomar/CherryCuts/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `CherryCutsChallenge` | Manuscript or source |
|---|---|
| `pendant` | Section 5, far-side descent |
| `heavy` | Section 5, shared charges |
| `detached` | Section 5, shared charges |
| `paid` | Section 5, shared charges |
| `glue` | Section 3, marked and unmarked costs |
| `paired` | Section 3, marked and unmarked costs |
| `shared` | Section 3, marked and unmarked costs |
| `coreBound` | Section 2, splitting cores |
| `overhead` | Section 2, nontrivial cores |
| `base` | Sections 4 and 5, branching weights |
| `overlapRate` | Sections 4 and 5, branching weights |
| `pathRate` | Sections 4 and 5, branching weights |
| `longRate` | Sections 4 and 5, branching weights |
| `journal` | Section 6, published recurrence comparison |
| `exchange` | Section 4, exchange avoidance |
| `forceCut` | Section 5, forced separation and distances |
| `distant` | Section 5, forced separation and distances |
| `noCherry` | Section 5, forced separation and distances |
| `multiple` | Section 2, disjoint blocks |
| `budget` | Section 5, normalized weight accounting |
