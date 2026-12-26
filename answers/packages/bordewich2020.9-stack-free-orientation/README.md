# Stack-free orientation of binary phylogenetic networks is NP-complete

[Dagstuhl item 7](../../../questions/bordewich2020.9.json) asks whether choosing the root edge and orienting a binary network without adjacent reticulations can be done in polynomial time. [Theorem 9](docs/paper.pdf) gives an NP-completeness proof. It applies even when an ordinary rooted orientation exists and when the root edge is prescribed. This settles the stack-free part of the [Huber et al. question](../../../questions/huber2023-orienting.2.json).

## Why the root choice matters

A triangle with an incoming edge has to send both remaining external edges out. A chain of triangles feeds variable cycles. The stack condition keeps each variable's bit constant around its cycle. A clause is a tree that accepts exactly when a true literal enters it. Joining copies by a bridge ensures that wherever the root is placed, an intact copy must still encode a satisfying assignment.

For bounded leaf count, the [manuscript](docs/paper.tex) gives a constructive algorithm. With L leaves, q leaves having a reticulation parent and s stack arcs, at most L + q + s edges cross any topological prefix. The resulting width bound permits optimization by a tree decomposition.

## Reproduce

The [algorithm](checks/orient.py) takes integer edge pairs and returns the minimum stack count, root edge and arc set, or `None` for an infeasible input. To use an existing decomposition, pass `decomposition=(bags, parents)` with children before parents and the root last. The default uses minimum-degree elimination. The uniform time bound in the paper uses the cited treewidth approximation.

```python
import sys
sys.path.insert(0, "checks")
from orient import minimum_stacks, sat_network

cost, root, arcs = minimum_stacks([(0, 1), (0, 2), (0, 3)])
assert cost == 0
edges, bridge, witness = sat_network([(1, -2, 3)], {1: True})
```

The [exhaustive oracle](checks/verify.py) uses the Python standard library. The [reduction test](checks/reduction.py) requires `z3-solver`. It compares truth tables with independent edge-list constraints, both at the bridge and over all root choices.

```sh
python3 -B checks/verify.py
python3 -B checks/reduction.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Formal scope

Lean proves that the generated network has valid incidences and admits an ordinary orientation, and that stack-free orientation is equivalent to satisfiability with either root policy. The reduction uses cyclic lists of occurrences and port incidences with rank certificates. The cut bounds, example families and exact table recurrence use finite edge sets. The paper gives the translations between encodings, the starting complexity of 3-SAT, the decomposition algorithm reference and the time analysis.

The [statement map](lean/palomar/StackOrientation/formalization.yaml) identifies the paper results. See the [proof guide](docs/REPORT.md), [credits](docs/CREDITS.md) and [Comparator configuration](lean/palomar/StackOrientation/comparator.json).
