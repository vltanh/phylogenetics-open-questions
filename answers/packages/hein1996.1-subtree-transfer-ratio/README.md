# Root-marker placement and paths from rooted agreement forests

[The paper](docs/paper.pdf) treats [the rooted transfer question](../../../questions/hein1996.1.json). The [published factor-two guarantee](../../../answers/literature--hein1996.1--olver-rooted-factor-two.json) uses a fresh shared leaf above the ordinary root. The unrooted approximation questions remain outside the result.

In a feasible unmarked agreement forest of rooted binary trees, a block can receive the fresh root marker precisely when its rootward paths avoid every other span in both trees. A linear traversal lists all eligible blocks. The optimal cost rises by at most one and stays equal precisely when some optimum admits such a block. A marked forest with $k$ cuts yields at most $k$ rooted transfers in $O(n(k+1))$ time.

## Using a forest

[Marker placement](checks/marker.py) takes a binary tree in postorder, with each node represented by its child indices, and a map from leaf indices to block indices. Supply the same block indices in both trees. `common_receivers` returns precisely the blocks that can take the marker at no extra cost.

[Path construction](checks/moves.py) takes ordinary trees as nested pairs of integer labels, a feasible marked partition and the fresh marker label. Each output gives the detached labels, their new sibling labels and the resulting ordinary tree. Run this example in `checks/`.

```python
from moves import transfers

source = (0, (1, (2, (3, 4))))
target = ((0, 3), ((1, 2), 4))
path = list(transfers(source, target, [{1}, {3}, {0, 2, 4, 5}], 5))
assert [(b, host) for b, host, tree in path] == [({1}, {2}), ({3}, {0})]
```

The path moves leaf 1 next to leaf 2 and leaf 3 next to leaf 0. Child order is immaterial. The algorithms take a feasible forest as input. The Red-Blue construction of an approximate forest is a published ingredient.

## Verification

Lean proves the rooted distance identity on binary trees, path existence from a marked forest, the visibility test and its recursive traversal, the additive optimum comparison and the equality criterion. The approximation bounds assume a feasible forest of cost at most twice optimum. The word-RAM transfer theorems require programs satisfying output contracts. The implementation costs and the Red-Blue algorithm are outside the kernel proof.

See the [formal targets](lean/palomar/TransferRatio/Solution.lean), [proof map](lean/README.md), [verification scope](docs/REPORT.md), [manuscript source](docs/paper.tex) and [credits](docs/CREDITS.md).

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
