# Quartets, splits, and spanning paths in Yushmanov orders

For `makarenkov1997.2`, the published circular-order theorems identify exactly which quartet relations and Buneman splits a Yushmanov order respects. With one anchor, the possible walks are exactly the Hamiltonian paths that are minimum spanning trees in the anchored ultrametric. The corresponding hereditary optimality condition characterizes tree metrics among metrics. All runs retain a true tree's circular order under perturbations less than half the shortest internal edge, and that bound is sharp.

An ordinary distance MST need not be contained in any Yushmanov distance basis. The package gives a linear-time construction of such an MST from the encoded order and its distances.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/sources.md) and [credits](docs/CREDITS.md)
- [MST from the encoding](scripts/encoding_mst.py) and [independent checker](checks/verify.py)
- [Lean draft](lean/QuartetSpanning/Core.lean) and [pinned standalone Palomar archive](palomar-source.zip)

Run `python scripts/encoding_mst.py encoding.json` with Python 3.10 or newer. The input gives a known valid additive Yushmanov encoding. Labels are numbered from zero, the anchor is first, and both distance lists follow the order after that anchor. The script accepts integer, decimal, or rational-string weights.

```json
{"order":[0,1,2,3],"anchor_distances":[4,6,6],"consecutive_nonanchor_distances":[6,4]}
```

Run `python checks/verify.py` to check all 729 four-vertex similarities with entries in `{0,1,2}`, 9,432 greedy runs under quartet perturbations, and 216 reconstructions and ordinary MSTs. Seven draft Lean proofs remain unfinished. Lean and Comparator were deferred.
