# Computing minimum cherry-picking covers on short-cycle networks

For binary level-one networks, the tree-child covering number is finite exactly for trees and trees attached to a sole root gall of cycle length at most four. Its finite value equals the orchard minimum. On short galls the orchard minimum has a product formula under a nesting condition. At a diamond with packed attachments of weights x, y, m all exceeding one, the survival minimum is (xy+1)m and the maximum incompatible family has size xym. Joining two such diamonds at a fork or triangle saves the product of their hybrid weights over the independent product.

The orchard recurrence allows thick diamonds along one chain with a restriction on descent through the hybrid, and separately a pair at the top fork or triangle. It supports indexed optimal rows. The unrestricted polynomial-time problem remains open.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map and reproduction](docs/FORMALIZATION.md) · [Source audit](SOURCE_AUDIT.md) · [Lean statements](lean/BlockCover/Main.lean) · [Source archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS)

## Using the recurrence

With `src` on the Python path, a `network.Network` uses distinct string identifiers for the vertices of a rooted binary level-one graph. In [cover.py](src/cover.py), `covering_number(N)` gives the ordinary optimum on the stated domains and raises `ValueError` outside them. `covering_number(N, tree_child=True)` gives the tree-child minimum or `None` for infinity. In that case `tree_child_obstruction(decompose(N))` gives an uncovered pair or a rooted triple. The latter has the sister pair nested inside a tuple.

```python
from cover import plan, sequence
from level_one import Gall

def diamond(p):
    a, b, h = [(p + c + "0", p + c + "1") for c in "abh"]
    return Gall((a,), (b,), h)

portfolio = plan((diamond("L"), diamond("R")))
assert portfolio.ordinary == portfolio.weight == 96
moves, survivor = sequence(portfolio, 95)
```

Use `plan(decompose(N))` for a graph. A zero-based index selects a row without enumerating the other rows. Use `survival=True` for aligned survivors. A plan with only an ordinary optimum has `weight=None` and rejects survival queries. The [independent checker](checks/verify.py) enumerates small optimal covers and replays the indexed rows on every restricted switching of the larger examples.
