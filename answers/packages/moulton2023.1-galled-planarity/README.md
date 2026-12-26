# Planarity of graph-indexed galled networks and tree-based expansions

For the network associated with a finite simple graph $G$, ordinary and upward planarity are equivalent to outerplanarity of $G$. Planarity after returning leaves to the original root is equivalent to $G$ being a cactus. Terminal and outer planarity are equivalent to $G$ being a linear forest. The upward drawing places donors on a line and uses upper semicircles for parent arcs. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

The construction is galled, temporal, normal and tree-based, with binary refinements retaining the source cone as a minor. The separate private-leaf expansion preserves ordinary and upward planarity of a rooted input and is terminal or outerplanar precisely when its underlying source graph is a cactus. [Proof scope](docs/REPORT.md)

Liu, Wu and Yu characterize planar, upward planar, terminal planar and outerplanar binary galled networks under a unary-root convention. Miyaji and colleagues give the general forbidden-structure criterion for terminal planarity using a fresh terminal vertex. [Binary galled preprint v2](https://arxiv.org/abs/2609.28597v2) · [Terminal planarity preprint v1](https://arxiv.org/abs/2603.16657v1)

## Reproduction

Install the Python dependency in your environment, then run the published example and the verification scripts from the package directory.

```sh
python -m pip install -r requirements.txt
python -B algorithm/galled.py algorithm/example.json --drawing --binary
python -B checks/verify.py
python -B checks/review.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The extracted archive has the Lake project at its root. Lean verifies family membership, cone and padding minors, and preservation of acyclicity under padding. [Comparator](lean/palomar/GalledPlanarity/comparator.json)
