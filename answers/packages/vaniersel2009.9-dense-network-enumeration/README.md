# Enumerating networks from dense rooted triplets

This answers `vaniersel2009.9`, the request to generate every level-two network consistent with a dense triplet input. The algorithm works at every fixed level cap. It counts leaf-labelled isomorphism classes exactly, supports indexing and uniform sampling, and enumerates with polynomial preprocessing and polynomial delay for fixed k. Networks may have arbitrarily many nested blobs. Each blob has at least three outgoing cut arcs, as required in the source.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Checks and formal gaps](docs/REPORT.md) · [Sources](docs/CREDITS.md)

From `checks/`:

```python
from itertools import combinations
from enumerate_networks import dense_family
from graphs import materialize

leaves = range(5)
required = [(b, c, a) for a, b, c in combinations(leaves, 3)]
family = dense_family(leaves, 2, required)
print(family.count)  # 18256
root, arcs = materialize(family.unrank(0), leaves)
```

`unrank` uses zero-based ranks. Iterating over `family` yields one graph expression at a time. `family.sample(rng)` uses a random generator with `randrange`. An optional fourth argument supplies forbidden rooted triplets. Run `python3 checks/verify.py` from the package root to replay the comparisons. Lean verifies SN-set laminarity and the cardinality bounds for the SN-set, home-choice, and suffix-candidate families. The localization and rank-access statements have proof placeholders. See the [verification report](docs/REPORT.md).
