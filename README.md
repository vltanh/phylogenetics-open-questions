# Constructing bounded-reticulation networks for trees on overlapping leaf sets

This package answers `bordewich2020.12`. **Claimed, with a prior published announcement.** Dorn and colleagues reported FPT in the two parameters asked for, the reticulation budget and the number of exceptional taxa, in Dagstuhl §4.2. They also announced FPT in the budget and number of input trees. The seminar report supplies a summary and an (O(k^2+\ell)) kernel claim.

Theorem 6 supplies a constructive proof and an FPT algorithm in (k) and the number of distinct observed leaf sets. The latter can stay fixed with unboundedly many exceptional taxa, for example when two disjoint leaf sets are used. A separate reference-tree proof constructs a solution by a bounded number of arc edits. The announced kernel-size bound remains outside these proofs.

- [Five-page paper](docs/paper.pdf) and [TeX manuscript](docs/paper.tex)
- [Source and test report](docs/REPORT.md) and [credits](docs/CREDITS.md)
- [Reference-tree solver](checks/overlap.py), [component and supertree solver](checks/components.py), and [independent network enumeration](checks/verify.py)
- [Lean model](lean/OverlapHybrid/Defs.lean), [theorem statements](lean/OverlapHybrid/Results.lean), and [Palomar package](lean/palomar/OverlapHybrid)

## Running the reference algorithms

From the package root, run `python3 checks/verify.py`. Label leaves with integers and write binary forks as nested pairs. Leaf sets may differ. Both solvers return the root, vertex set, and directed arc set of an optimum network if its rank is within the budget. An infeasible budget returns `None`.

```python
import sys
sys.path.insert(0, "checks")
from components import solve_components
from overlap import solve

trees = [((0, 1), 2), ((0, 2), 1), ((1, 3), 4)]
net = solve_components(trees, 1)
assert net is not None
assert solve(trees, 1) is not None
```

These implementations enumerate placements or partitions directly. The FPT algorithms in the paper use bounded-treewidth monadic second-order model checking for those steps. The eleven Lean targets were checked statically. Ten implementation proofs remain open and Lean compilation is deferred.
