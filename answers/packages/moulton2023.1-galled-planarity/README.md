# Straight-line drawings for galled networks and tree-based expansions

A donor represents each source vertex. An edge becomes a reticulation with those donors as parents. Private leaves make this a galled, normal, temporal tree-based network. For a source graph on $m$ vertices the criteria are as follows.

| Network property | Source graph |
| --- | --- |
| Planar or upward planar | Outerplanar |
| Planar after returning leaves to the root | Cactus |
| Terminal planar or outerplanar | Linear forest |

For the planar family, the [algorithm](algorithm/galled.py) reads a donor order around the apex of a plane cone embedding. The drawing uses straight arcs and integer coordinates in a box of side $4m$. The parent arcs meet at a reticulation above the midpoint. If a longer interval shares the right endpoint, the reticulation leaf tilts left. Otherwise it tilts right.

```sh
python3 -m pip install -r requirements.txt
python3 -B algorithm/galled.py algorithm/example.json --drawing --binary
```

The `positions` map supplies coordinates for every vertex of `network`. Draw every listed arc by joining its endpoints with a segment. The binary refinement has its own temporal assignment. With `--pad`, the input instead supplies a rooted network as an arc list with root and leaves. Subdivision and private leaves preserve ordinary and upward planarity of this input inside the normal temporal tree-based class.

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Mathematical scope](docs/REPORT.md) · [Lean correspondence](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Comparator](lean/palomar/GalledPlanarity/comparator.json)
