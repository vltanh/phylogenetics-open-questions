# Geodesic convexity of binary ranked trees in the ranked tree-child network graph

[Theorem 4 and Theorem 6](docs/paper.pdf) answer [Moulton and Spillner’s question on tree endpoints](../../../questions/moulton2025.2.json). For all pairs of binary ranked trees on the same labels, unit rNNI* and rNNI distances are equal. Every shortest rNNI* path between them stays among trees.

For each pair of ranks take the finest common coarsening of their partitions. Its rank is the number of taxa minus the number of blocks. Each column of horizontal rank differences starts with ones and ends with zeros. Count inversions of the column sums to obtain the distance.

For [network endpoints](../../../questions/moulton2025.1.json), Theorem 8 gives a threshold algorithm. For arbitrary binary ranked tree-child networks the exact distance threshold test is fixed-parameter tractable in the excess over the number of differing ranks. Polynomial time for unrestricted network distance remains open.

## Computing paths

Each taxon is a bit position, each cluster a nonzero bit mask, each layer a sorted tuple of masks and each chain a tuple of layers from the singleton partition to the full block. Supply valid chains on the same labelled set. From `checks/` the following example has distance three and differs at two ranks.

```python
from full_graph import tree_distance, tree_path
from surplus import shortest_within

a = ((1, 2, 4, 8), (3, 4, 8), (3, 12), (15,))
b = ((1, 2, 4, 8), (2, 5, 8), (5, 10), (15,))
assert tree_distance(a, b) == 3
assert len(tree_path(a, b)) == 4
assert shortest_within(a, b, 0) is None
assert len(shortest_within(a, b, 1)) == 4
```

[Tree distance and tree paths](checks/full_graph.py) require partition chains. [The network solver](checks/surplus.py) accepts overlapping covers. Its last argument is the allowed excess. It returns a shortest path or `None` if the threshold fails.

## Verification

[The source](docs/paper.tex) states the graph model and its relation to the original problem. Lean uses the maximal cover chains of Moulton and Spillner. It proves connectivity, the inversion formula, distance equality, geodesic convexity, the mixed-step criterion, the local branching bound and the threshold equivalence. The network correspondence is external. The paper supplies the search and running-time argument.

The [Solution](lean/palomar/RankedDistance/Solution.lean) gives the exact targets. [Isometry](lean/RankedDistance/Isometry.lean) supplies the length and realizing walk. [Convex](lean/RankedDistance/Convex.lean) rules out departures from trees. [Threshold](lean/RankedDistance/Threshold.lean) and [Hamming](lean/RankedDistance/Hamming.lean) treat arbitrary endpoints. The independent [Challenge](lean/palomar/RankedDistance/Challenge.lean) contains statement placeholders. The axiom audit covers the library and Solution.

```sh
python3 -B checks/full_graph.py 5
python3 -B checks/surplus.py
cd lean
python3 -B scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```

The graph check propagates departures from trees along all shortest paths from each source up to relabelling. It compares both breadth-first distances with the inversion count and checks the tree path move by move. The network check enumerates ordered endpoint pairs on four taxa and tests each optimum and the threshold below it.

Optional experiments include [C++ graph search](checks/finite_graph.cpp), [rankwise retraction constraints](checks/retraction.py) and [local component expansions](checks/projection.py). These experiments are independent of the metric proofs.
