# Algorithm A2 can realize a circular split metric with excess faces

A permitted clockwise greedy scan for [Algorithm A2](https://doi.org/10.1109/TCBB.2011.109) finds a minimum incident-clique partition for a nine-taxon circular split metric. The resulting COOP network realizes every input distance and retains four bounded faces under the prescribed pruning. A cycle with two noncrossing chords realizes the same distances with three bounded faces. Joining copies at a common boundary anchor gives an arbitrarily large additive excess.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact Python replay](checks/verify.py) for the partition, construction, embeddings, graph distances, edge essentiality, and sample vertex sums
- [Lean witness](lean/CoopFaceExcess/Main.lean), [proof scope and verification](docs/REPORT.md), and [standalone Palomar source](submission/palomar-submission.tar.gz)
- [Credits](docs/CREDITS.md)

The mathematical claim concerns the starting-point freedom in the published procedure. The Java release’s tie-breaking is untested.

With Python 3.11 or later and the pinned Lean toolchain:

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
(cd submission && sha256sum -c SHA256SUMS)
```
