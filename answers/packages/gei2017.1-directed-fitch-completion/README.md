# Arc addition and deletion for directed Fitch graphs

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCE_AUDIT.md) · [Formalization](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md) · [Editing](tournament-editing/README.md)

**Claimed** for [gei2017.1](../../../questions/gei2017.1.json). An arc from a gene to another records a marked transfer on the target lineage below the least common ancestor. A modification changes an ordered arc while keeping the leaf set fixed.

| Operation | Decision complexity | Condition |
|---|---|---|
| Add arcs | NP-complete | Even for tournaments |
| Delete arcs | NP-complete | Even for semicomplete digraphs with all missing off-diagonal arcs from one part to another |
| Delete arcs | Polynomial | Oriented digraphs, including tournaments |
| Edit arcs | NP-complete | Even for tournaments, with a total budget or equal separate caps |

The addition reduction transfers approximation ratios from tournament feedback vertex set with arbitrarily small fixed loss. The deletion reduction gives a layout whose excess above the minimum linear arrangement cost is at most the excess of the deletion solution above optimum. For arbitrary inputs, forced nonarcs and binary branching give a deletion algorithm running in `O(2^k N^3)` time for budget `k` on `N` vertices.

## Find a deletion witness

From the package directory run the following example.

```sh
PYTHONPATH=checks python3 -B - <<'PY'
from deletion import delete
arcs = {(0, 1), (1, 0), (0, 2), (1, 2)}
kept, paths, marks = delete(3, arcs, 1)
print("Deleted", arcs - kept)
print("Leaf paths", paths, "marked prefixes", marks)
PY
```

The [solver](checks/deletion.py) takes a set of ordered pairs on labels starting at zero. It returns retained arcs, prefix-free leaf addresses and marked prefixes, or `None` for an infeasible budget. In this example leaf 2 misses both other leaves, so they must lose at least one direction between them.

## Verification

**AI reviewed and Lean verified.** The [proof map](docs/FORMALIZATION.md) gives the exact graph, cost and search statements and the boundary of the kernel checks. The [companion paper](tournament-editing/docs/paper.pdf) and [editing proof map](tournament-editing/docs/FORMALIZATION.md) cover mixed editing and the source's separate caps. Each development has its own local checks and source archive.
