# Quartets, splits, and spanning paths in Yushmanov orders

Published circular-order theorems identify the quartet relations and Buneman splits that a Yushmanov order respects. For a fixed anchor, the backward walks are precisely the paths that minimize spanning-tree weight in the anchored ultrametric.

The manuscript gives a hereditary optimality criterion for tree metrics and a sharp half-internal-edge bound for preserving their circular orders. It gives a positive tree metric whose ordinary-distance MST lies outside every Yushmanov distance basis, and constructs an ordinary-distance MST from the encoded distances in linear time.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Published source comparison](docs/sources.md) and [credits](docs/CREDITS.md)
- [MST from the encoding](scripts/encoding_mst.py) and [exact checker](checks/verify.py)
- [Lean claim map](docs/CLAIM_MAP.md), [proofs](lean/QuartetSpanning/Core.lean), and [standalone source archive](palomar-source.zip)

Run `python scripts/encoding_mst.py encoding.json` with Python 3.10 or newer. The input gives a valid additive Yushmanov encoding for a tree metric. Labels are numbered from zero, the anchor comes first, and both distance lists follow the order after the anchor. Weights may be integers, decimals, or rational strings.

```json
{"order":[0,1,2,3],"anchor_distances":[4,6,6],"consecutive_nonanchor_distances":[6,4]}
```

Run `python checks/verify.py` for finite greedy-path, perturbation, tree reconstruction, and MST comparisons. Run `lake build` from `lean` and `lake env lean scripts/Audit.lean` for the pinned Lean build and target axiom audit.
