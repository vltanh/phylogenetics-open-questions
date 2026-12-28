# Voltage cuts and robust Kalmanson orders for resistance distances

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

An electrical network has Kalmanson resistance in some terminal order exactly when the voltage threshold rows, complemented away from a common anchor, have the consecutive-ones property. All such orders result. One order works throughout a positive conductance box exactly when it works at every corner. For all positive conductances a prescribed order works exactly when no vertex-disjoint paths join alternating terminals.

The weighted criterion needs no supplied order or planar embedding. The corner test requires one common order throughout independent edge intervals. A crossing forest yields a rational obstruction to the all-weight guarantee, even if one particular weighting is Kalmanson.

## Finding an order

Run the [weighted test](checks/weighted.py) on a conductance box.

```sh
python3 -B checks/weighted.py checks/cycle.json
```

Vertices run from zero through `n−1`. Give the `edges` as unordered pairs and the `terminals` as a list. Supply either `box` with an interval per edge or `weights` listing conductance vectors in input edge order. Use integers or quoted rationals such as `"1/2"`. The first terminal is the anchor. The output gives the adjusted rows and a common order, or `null` for an impossible order. This implementation uses a subset search suitable for small examples. The polynomial algorithm for an explicit list of matrices uses PQ-trees.

## Guarantee for all assignments

The [uniform test](checks/classify_uniform.py) treats the terminal order as prescribed. It searches simple paths and returns a forest and exact violating conductances when a crossing exists.

```sh
python3 -B checks/classify_uniform.py checks/example_k4.json
```

Lean proves the voltage rows, anchor reduction, common-order equivalence, box interpolation, forest identities, linkage criterion, rational witness and pendant cancellation. The voltage interpretation of the forest quotient uses classical electrical theory. PQ-tree recognition, cost bounds and Python implementations are outside Lean.
