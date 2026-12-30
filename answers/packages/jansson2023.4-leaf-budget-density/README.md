# Optimal rooted triplet trees with a leaf budget

For arbitrary rooted triplets with nonnegative rational weights, exact algorithms select a prescribed number of labels and return a tree maximizing displayed weight. A table of restricted hierarchies is fixed-parameter tractable in the supplied co-occurrence treewidth. A subset algorithm takes $O^*(3^n)$ time. A support approximation transfers with loss at most three, and exactly for compatible inputs. The problem is W[1]-hard in the leaf budget even with a common outgroup.

The algorithms cover the full leaf-budget question, including conflicting observations. A tree decomposition controls running time but is optional. The budget constrains retained labels. Internal vertices are unrestricted.

The [paper](docs/paper.pdf) and [proof map](docs/FORMALIZATION.md) describe the exact recurrences and their assumptions. The [verification instructions](VERIFICATION.md) cover the [Lean library](lean/), [Comparator](lean/palomar/LeafBudget/comparator.json), and direct tree checks.

Each input row lists the close pair, the outgroup and an optional nonnegative rational weight. Repeated rows contribute separately. Select `dense` for subset splits, `sparse` for a decomposition by minimum-degree elimination, or `auto` for compatibility testing followed by an exact search. The running time of `sparse` depends on the constructed bag size.

```python
from checks.solver import solve

data = {'taxa': [0, 1, 2, 3, 4], 'leaves': 4,
        'triplets': [[0, 1, 2], [0, 2, 1, 3], [0, 3, 1, 5]]}
for method in ('dense', 'sparse'):
    result = solve(dict(data, method=method))
    assert result['score'] == '8'
    print(result['tree_newick'])
```
