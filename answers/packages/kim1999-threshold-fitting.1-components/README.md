# Tree fitting with a fixed short-distance cutoff

Draft answer to [kim1999-threshold-fitting.1](../../../questions/kim1999-threshold-fitting.1.json)
from §8 of the 1999 tutorial by Junhyong Kim and Tandy Warnow. With
each positive fixed cutoff, the thresholded nearest-tree problem is
NP-complete and inherits the ordinary (9/8) approximation hardness.
Padding also makes the density of short pairs arbitrarily small.

The draft gives a decomposition by the connected components of the
short-pair graph, an exact algorithm parameterized by maximum component
size, and a quadratic forest case. The positive-length version can
have an infimum without an optimizer. The forest result decides exact
positive feasibility and constructs a witness.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checker](checks/verify.py), run with `python checks/verify.py`
- [Lean proofs](lean/palomar/ThresholdFit/Solution.lean) and [standalone archive](threshold-fit-palomar.zip)

The exact checker exercises the forest formula and the unattained-infimum example. Lean verifies the long-pair inequality, the pointwise cutoff and component comparisons, and both forest path inequalities. The manuscript gives the tree constructions, the LP argument, and the complexity reductions. The general approximation question remains open in this draft.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. See [credits](docs/CREDITS.md) for attribution.
