# Counting and enumerating networks from dense rooted triplets

For any fixed level cap and dense required triplets, the algorithm counts reduced leaf-labelled networks up to isomorphism with polynomial preprocessing and enumerates them with polynomial delay. Indexed access and uniform sampling allow forbidden triplets and an exact or minimum total reticulation count.

The networks are simple, rooted and binary. Each nontrivial blob has at least three exits. Each required triplet can use its own switching. The graph decomposition, the bijection from accepted decorations to networks and the running-time bound are paper proofs.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Proof map](docs/FORMALIZATION.md) · [Sources](docs/CREDITS.md)

## Using the ranked family

Run from the package directory.

```python
import sys
from itertools import combinations
from random import Random
sys.path.insert(0, "checks")
from enumerate_networks import dense_family
from graphs import materialize

leaves = range(5)
required = [(b, c, a) for a, b, c in combinations(leaves, 3)]
family = dense_family(leaves, 2, required)
classes = family.by_reticulations()
assert sum(group.count for group in classes.values()) == family.count
if classes:
    optimal = classes[min(classes)]
    root, arcs = materialize(optimal.unrank(0), leaves)
    sample = optimal.sample(Random(3))
```

A row `(a, b, c)` denotes the triplet with outgroup `c`. The optional fourth argument of `dense_family` gives forbidden rows. The positive observations must cover every triple. Ranks start at zero. The cost dictionary contains precisely the attainable reticulation totals. Each value supports iteration, random access and sampling. An inconsistent instance gives an empty dictionary.

[Verification](VERIFICATION.md) covers the pinned Lean build, the [Comparator](lean/palomar/DenseEnumeration/comparator.json), the archive and the independent graph tests.
