# Exact maximum-weight triplet consistency

This package answers `vaniersel2009-uniqueness.4`. It constructs an optimal level-two network for a signed table of rooted triplets, and handles every fixed level cap. The exact score algorithms take O(3ⁿ + m) time for trees, O(4ⁿ + m) for level one and O(11ⁿ + m) for level two. The last bound generalizes to Oₖ((5k+1)ⁿ + m) at cap k ≥ 2.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources and related questions](docs/CREDITS.md) · [Verification](docs/REPORT.md)

From the package root, run `python3 checks/verify.py` for the independent oracles or `python3 checks/benchmark.py` for four signed level-two examples.

```python
import sys
sys.path.insert(0, "checks")
from optimize import optimize
from constrained import constrained_optimum

taxa = ["a","b","c","d"]
weights = [("a","b","c",6), ("a","c","b",-4), ("d","b","c",3)]
score, (root, arcs) = optimize(taxa, 2, weights)
answer = constrained_optimum(taxa, 2, weights, forbidden=[("b","c","a")])
```

Triples use the third argument as the outgroup. The graph labels the leaves by their zero-based indices in the sorted taxon list. `constrained_optimum` returns the soft score and a graph, or `None` on infeasible hard observations. Input need not be dense. Each nontrivial blob has at least three exits.

The [Lean source](lean/WeightedNetworks/Results.lean) and [standalone Palomar package](lean/palomar/WeightedNetworks/formalization.yaml) have six unfinished proof targets. Lean compilation is deferred.
