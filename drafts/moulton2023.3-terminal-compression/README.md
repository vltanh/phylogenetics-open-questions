# Compression preserves terminal planarity

**Claimed** for `moulton2023.3`. The answer is yes for every finite simple rooted DAG with all sinks named. Collapsing each arc whose tail has one outgoing arc and whose head has one incoming arc preserves both terminal planarity and the possible cyclic orders of all distinct terminals. For a normal phylogenetic network this yields an exact characterization by the pyramid property of its hardwired cluster family. [Moulton and Wu, Section 6, p. 1296](https://doi.org/10.1109/TCBB.2022.3185670)

The [four-page manuscript](docs/paper.pdf) and [TeX](docs/paper.tex) prove a bijection between the spherical rotation systems of the terminal-augmented graphs before and after compression. An embedding lifts by separating the consecutive incoming and outgoing arcs in a small disk. The unary-root and labelled-sink cases are included.

## Certificates and drawings

```sh
python algorithm/terminal.py algorithm/example.json --drawing
python algorithm/terminal.py algorithm/example.json --obstruction
python checks/verify.py
```

The recognition code uses NetworkX. The compression, rotation checker, projection and lifting routines use the Python standard library. Supply distinct nonnegative integer vertex identifiers, the root, the list of named sink vertices and the directed arcs. Output includes the compressed network, path classes, apex and clockwise neighbor lists for both augmented graphs. The order around the apex is the root-and-leaf order.

With `--drawing`, the reference coordinates are integers and the apex is the inversion center. For an original edge with endpoints at reference points `p,q`, transform the whole segment by `y ↦ (y−a)/||y−a||²`, where `a` is the apex point. This gives explicit curves on a terminal-planar drawing. With `--obstruction`, a negative instance returns a Kuratowski subdivision in the compressed augmentation when requested.

[Sources](docs/CREDITS.md) · [Checks and proof status](docs/REPORT.md) · [Palomar source](lean/palomar/TerminalCompression/formalization.yaml)
