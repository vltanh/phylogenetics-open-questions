# Lassoing and corralling rooted trees from sparse subtree weights

For proper equidistant rooted trees, normalize each observed subtree length by the size of its leaf set. A constant linear combination of the cluster columns can remove positive target coordinates and introduce negative coordinates when the resulting support is laminar. Corralling excludes every such removal. Topological lassoing excludes every nonzero allowed direction. Exact rational tests apply to mixed orders as well as fixed k. A gain graph gives a faster fixed-tree test for triples.

See the [paper](docs/paper.pdf) for the sign criterion and the [formal correspondence](docs/FORMAL_ALIGNMENT.md) for its precise hypotheses.

## Example

Use leaf labels in `range(n)` and list only the proper nonsingleton clusters. The sparse triples below identify edge weights on the given tree while permitting a competing tree that omits a cluster.

```python
from itertools import combinations
from checks.all_orders_rank_check import classify

T = ((1,2), (3,4), (1,2,3,4))
S = [(0,1,2), (0,2,4), (1,2,4), (1,3,4)]
result = classify(5, T, S)
assert result["equidistant"] and not result["weak"]
print(result["corral_witness"])
assert classify(5, T, combinations(range(5), 3))["strong"]
```

`classify` returns `equidistant`, `weak`, `topological` and `strong` decisions. On failure of topology or corralling, the corresponding witness gives the target and competitor as pairs of root height and cluster lengths. Pendant lengths equal the root height minus the sum of incident ancestral cluster lengths. The solver enumerates hierarchies and column bases and is intended for small instances.

## Reproduction

In the catalogue package run the following commands.

```sh
python3 checks/verify.py
python3 checks/check_boundary.py
python3 checks/all_orders_rank_check.py
python3 checks/check_package.py
python3 submission/build_package.py
(cd submission && sha256sum -c SHA256SUMS)
```

Run the Lean commands in `lean/` or in the extracted archive root.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/AllOrders/comparator.json
lake comparator --config=palomar/TripleGain/comparator.json
```
