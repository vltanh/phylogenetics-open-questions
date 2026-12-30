# A linear-space quartet oracle for unrooted phylogenetic networks

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Scope](COVERAGE.md) · [Sources](RESEARCH.md) · [Replay](docs/AUDIT.md)

**Claimed resolution of `gambette2012-quartets.1`.** Given an unrooted binary network with $N$ vertices and $n$ taxa, the algorithm takes $O(N)$ time and space to preprocess the graph, answers any quartet in $O(1)$ time and lists all consistent quartets in $O(N+n^4)$ time. The bounds hold uniformly in the level. The input term is unavoidable even for level two with four taxa.

A bridge can force the quartet. Otherwise the four leaves specify ports in a single blob. Two-edge cuts in that blob give a tree of polygons and cubic graphs. For a chain of such pieces, the compatible permutations of disjoint paths are determined by prefix counts. Within a cubic graph, split at three-edge cuts and group adjacent planar parts. Each marked edge occurs along a path of groups. A failed pairing must be visible in a common group, either on a face or on a triple bond.

## Use the oracles

Run with Python 3.11 or later and the [dependencies](checks/requirements.txt). The [example input](checks/example.json) uses dense vertex indices, an undirected edge list and an optional list of the leaves. The library returns a bit mask for a query in the order $ab\mid cd$, $ac\mid bd$, $ad\mid bc$. The command line lists quartets as arrays `[a,b,c,d]` for the pairing $ab\mid cd$.

```sh
python3 -B checks/uniform.py checks/example.json
python3 -B checks/oracle.py checks/example.json
python3 -B checks/verify.py
```

The [uniform oracle](checks/uniform.py) implements cut decomposition, [cubic projections](checks/cubic.py), face tests and turn counts. Its reference construction finds cuts by repeated bridge searches and uses [sparse tree indexes](checks/navigation.py). It spends up to $O(N^3)$ preprocessing time and $O(N^2)$ space, with constant-time queries under the usual dictionary cost convention. The paper gives the linear construction using linear cut algorithms and tree indexes.

The [fixed-level oracle](checks/oracle.py) independently tabulates ordered marks on generator sides. The table can be expensive at high level. Its [example output](checks/example-output.json) includes the table statistics. Both oracles expose `query` and a streaming `all_quartets` iterator. The JSON commands materialize the output.

## Verification

The [Lean project](lean/) proves the numbered graph reductions, transfer rules, finite boundary and obstruction criteria, lookup identities and counting results. The [scope](COVERAGE.md) distinguishes these proofs from the cited graph algorithms and the topological and runtime arguments. The [audit](docs/AUDIT.md) describes the independent checks, [Comparator configuration](lean/palomar/QuartetOracle/comparator.json), [source archive](palomar-source.zip), [checksum](palomar-source.zip.sha256) and [manifest](MANIFEST.sha256).
