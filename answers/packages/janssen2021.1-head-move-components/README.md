# Components of the first-tier local head-move space

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

In rooted binary networks with one reticulation, the rooted exterior with a hole marked by the taxon set below the cycle top classifies the components under distance-one head moves. A local swap is legal exactly when the adjacent pendant root cannot reach the reticulation.

The [question](https://doi.org/10.7155/jgaa.00559) concerns all tiers. This gives a classifier and a construction of paths for every finite taxon set in the first tier. The classification for higher reticulation tiers and exact distances within components remain open.

## Classifying networks

The [classifier](checks/classify.py) reads JSON containing networks `N` and `M`. Each has integer edge pairs in `edges` and a string for each leaf in `labels`. Vertex zero is the root. It validates both inputs and compares the marked exteriors.

```sh
python3 -B checks/classify.py < checks/example.json
```

The [normalizer](checks/normalize.py) constructs a trace of splits, merges and swaps on the cycle. It reads the two sides ordered from the cycle top downwards and reverses each list to work from the reticulation. Reflection costs no head move.

## Proof scope

Lean proves the classification in cycle coordinates, root reachability, the exact radius and surgery rules, split realization, the precedence criterion and both directions of the raw swap test. Graph decomposition, the isomorphism correspondence and the Python implementation are on paper.
