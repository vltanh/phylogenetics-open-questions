# Reconstructing normal networks from rooted triples with comparable near-siblings

Within binary normal networks with no near-stacks and no incomparable near-siblings, the displayed rooted triples determine the network up to a rooted label-preserving isomorphism. Comparable near-siblings may form arbitrarily long chains. The candidate test follows such a chain until a path around the highest reticulation becomes available.

[The paper](docs/paper.pdf) gives the recognition test, reconstruction by deletion and reattachment, and the characterization of pendant extensions of the Figure 8 collision. See the [TeX source](docs/paper.tex), [question and scope](docs/RESEARCH.md), [proof map](docs/FORMALIZATION.md) and [Lean build instructions](lean/README.md).

## Reconstruct a network

```sh
python3 -B checks/reconstruct.py checks/example.json
```

Use a JSON object with a nonempty `labels` array of distinct nonnegative integers and a `triples` array giving the complete displayed triple set. Each row `[x, y, z]` denotes `xy|z`, with the first pair interchangeable. For example, `{"labels":[0,1,2],"triples":[[0,1,2]]}` describes a tree with cherry 0, 1.

The [solver](checks/reconstruct.py) returns the root and directed edges, assigning negative identifiers to internal vertices. It checks the resulting network and computes its displayed triples by disjoint paths. Rows that cannot arise in this class cause rejection. The visibility formula selects a single candidate set per ordered pair, and the fourth test needs one representative. The algorithm takes O(n⁵) word operations and O(n³) space for n labels. Its final display check takes O(n³) time.

## Reproduce the finite checks

```sh
python3 -B checks/verify.py
python3 -B checks/verify.py --census 6
```

The [checks](checks/verify.py) compare switching calculations, candidate tests and reconstruction. The larger census includes a separate search in the broader class of binary normal networks with at most two reticulations. The reconstruction theorem has no reticulation bound.
