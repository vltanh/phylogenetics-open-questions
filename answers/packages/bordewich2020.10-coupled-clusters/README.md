# Combining multifurcating trees by local triples and binary coverage

**Partial solution to [Dagstuhl Report 19443, problem 8](https://doi.org/10.4230/DagRep.9.10.134).** Given rooted trees on the same taxa, find a minimum-reticulation network within a budget `k` that displays them. Every input must be displayed by a single switching. Different inputs may use different switchings.

A row lists the proper nonsingleton clusters of a tree. After removing rows contained in others, let `b` count those with at least two clusters. The [paper](docs/paper.pdf) gives a fixed-parameter algorithm in `k + b`, and another bound using the treewidth of a selected graph of marked clusters and row incidences. Its finite criterion solves rooted triple constraints in components separated at the reticulations.

The budget alone suffices when covering the rows missing at most `k` binary clades requires at least `2^k − 1` distinct binary refinements. The search completes uncovered rows, then packs any residual demands into one row. This promise allows profiles with no binary inputs and unbounded degree, row count and incidence width. The unrestricted budget-only question remains open here.

## Example

The [rank-two family](checks/examples.py) places one taxon next to different pendant edges. Conflicting cherries force distinct refinements. The remaining rows include every pair of caterpillar clades together with a common demand. From the package root, run the following in Python 3.10 or later.

```python
import sys
sys.path.insert(0, "checks")
from examples import fans
from completion import branches, needs_capacity
from oracle import answer, switch_clusters

taxa, rows, pivots, witness = fans(7)
assert all(len(t) < len(taxa) - 2 for t in rows)
assert needs_capacity(taxa, pivots, 2)
choices = switch_clusters(witness, taxa)
assert answer([choices], rows)
assert any(answer([choices], p) for p in branches(taxa, rows, pivots, 2))
```

## Verification scope

The [Lean proofs](lean/CoupledClusters.lean) cover the graph reductions, width bounds, component criterion, completion bound, preservation of optimal rank and machine implications. The machine results assume `HostRun` or `PackedRun`. Their algorithmic justification uses external results in the [manuscript](docs/paper.tex). The [Python solver](checks/components.py) uses exhaustive template search for finite checks.

See the [proof map](docs/FORMALIZATION.md), [scope report](docs/REPORT.md), [verification commands](VERIFICATION.md) and [sources](docs/CREDITS.md). The [Challenge](lean/palomar/CoupledClusters/Challenge.lean) and [Solution](lean/palomar/CoupledClusters/Solution.lean) share graph and machine definitions. The [metadata](lean/palomar/CoupledClusters/formalization.yaml) and [Comparator configuration](lean/palomar/CoupledClusters/comparator.json) identify the checked targets.
