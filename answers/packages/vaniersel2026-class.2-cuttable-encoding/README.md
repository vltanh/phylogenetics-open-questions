# Shortest-distance reconstruction after cutting leaf chains

Work on [vaniersel2026-class.2](../../../questions/vaniersel2026-class.2.json).

The prototype reconstructs unit-length networks when deleting long leaf-adjacent chains leaves forest components covered by observable triplet distances. It also places shorter chains using observed distances to already reconstructed endpoints. The class includes 5-cuttable single-blob networks of arbitrarily large level with empty generator sides. For every cuttable parameter, a pair of distinct networks displays precisely the same quartets and has identical shortest leaf distances under positive edge weights.

The separate literature record connects cuttability with Huber et al.'s shortest-distance classification at level at most two and with a published induced-quarnet convention at level at most three.

- [Draft manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and scope review](docs/RESEARCH.md)
- [Reconstruction code](src/shortest_reconstruction.py) and [synthetic checker](checks/verify.py)
- [Lean draft](lean/README.md) and [Palomar source archive](CuttableEncoding-source.tar.gz)

Run `python -B checks/verify.py` from this directory. The three Lean proofs are unfinished, and Lean compilation and Comparator were deferred.
