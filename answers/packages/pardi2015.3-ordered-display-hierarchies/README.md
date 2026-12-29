# Recovering reticulation order from weighted displays and ordered sites

[Pardi and Scornavacca](https://doi.org/10.1371/journal.pcbi.1004135) ask whether site order can reduce ambiguity between phylogenetic networks. In [Figure S10](https://doi.org/10.1371/journal.pcbi.1004135.s001), the same weighted trees can occur with exactly the same frequencies. The probability that a given tree recurs separates the networks. With binary symmetric mutation, the site laws already differ on a word of at most three consecutive patterns, even when the positive edge lengths are unknown and can differ between networks. The bound is sharp. There are positive transitions for which all adjacent-pair probabilities coincide.

## Identification and its limits

At each nonroot vertex a binary decision tree chooses an incoming attachment. Its switches are independent stationary Markov chains with positive stationary masses and a nonzero second eigenvalue of absolute value less than one. At every aligned position, even unused switches advance. A weighted arc records a parent and the total attachment length.

On a finite rooted branching skeleton with positive lengths, assume that nonroot internal vertices have at least two distinct children and different routes to any one taxon have different lengths. The display marginal and joint display laws at lags 3 and 6 determine the weighted skeleton, the incoming decision trees and their switch laws up to exchanging children and switch states. A finite word bound applies to ordered binary symmetric sites with a root reference taxon. Its attenuation can be learned if both roots branch.

The results concern population laws. They leave the division of a total length along a stack unspecified. If route lengths tie, distinct labelled triangles can agree at every site order.

## Paper and proofs

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Statement table](docs/theorem-map.tsv) · [Audit report](docs/REPORT.md) · [Credits](docs/CREDITS.md)

The Lean proofs follow the paper's arguments. The [audit report](docs/REPORT.md) explains the representation of graphs, probability laws and the passage from the published figure to weighted tripods.

## Local checks

Run from the package root with Python 3.10 or later, PyYAML, jsonschema and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
python3 -B checks/verify.py
python3 -B checks/catalogue.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
python3 -B checks/package.py
```

The [verification guide](docs/VERIFICATION.md) covers the independent examples, proof dependencies and kernel replay. The [standalone archive](submission/palomar-source.zip) includes the [Comparator configuration](lean/palomar/OrderedDisplays/comparator.json) and [formalization metadata](lean/palomar/OrderedDisplays/formalization.yaml).
