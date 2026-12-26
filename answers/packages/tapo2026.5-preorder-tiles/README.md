# Stable-slot preorder tiles for the balanced-distance update

Work on [tapo2026.5](../../../questions/tapo2026.5.json).

The nested balanced-distance update in scikit-bio 0.7.3 can be scheduled as preorder intervals grouped by writable cache line. Stable-slot preorder blocks keep the one stored distance for each pair accessible from either matrix axis. For (k) old nodes, (W) nested changes and (B) words per line, the schedule uses (O(k+W/\sqrt B)) modeled transfers. It keeps one writer per matrix line and amortizes the cost of splitting blocks.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and verification review](docs/RESEARCH.md)
- [Reference implementation](src/preorder_tiles.py) and [synthetic checks](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone Palomar source](PreorderTiles-source.tar.gz)

Run `python -B checks/verify.py` from this directory. The checks use exact rational arithmetic and logical cache-line addresses. Wall-clock speedup and high-thread-count bandwidth behavior remain unmeasured. Four Lean proofs are unfinished and compilation was deferred.
