# Compression preserves terminal planarity

For a finite simple rooted DAG with named sinks, contracting arcs whose tails have outdegree one and whose heads have indegree one preserves terminal planarity. The spherical rotations of the two apex augmentations correspond, preserving the cyclic root-and-sink order when those terminal vertices have distinct representatives. A normal phylogenetic network is terminal planar precisely when its hardwired cluster family is a pyramid. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1109/TCBB.2022.3185670)

## Certificates and drawings

Install NetworkX from `requirements.txt` for recognition and the executable tests.

```sh
python algorithm/terminal.py algorithm/example.json --drawing
python algorithm/terminal.py algorithm/example.json --obstruction
python -B checks/verify.py
python -B checks/package.py --check
```

Supply distinct nonnegative integer vertex identifiers, the root, the list of named sinks and the directed arcs. Output includes the compressed network, path classes, apex and clockwise neighbor lists for both augmented graphs. The order around the apex records the terminals.

With `--drawing`, the reference coordinates are integers and the apex is the inversion center. For each old edge, invert its full straight segment about that center to obtain a curve in a terminal-planar drawing. With `--obstruction`, a negative instance returns a Kuratowski subdivision of the compressed augmentation.

Lean verifies preservation of clusters and distinct terminal representatives with at least two sinks. It also checks the apex-list projection and the local rotation splice identities. Global spherical lifting, the planarity equivalence and the pyramid characterization are manuscript results. [Sources](docs/CREDITS.md) · [Verification scope](docs/REPORT.md) · [Comparator](lean/palomar/TerminalCompression/comparator.json)
