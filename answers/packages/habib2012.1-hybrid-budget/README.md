# Counting hybrid vertices under a level bound for dense rooted triplets

A witness must display every requested triplet, and may display others. Its cost counts all hybrids, while the level cap limits the hybrids in any individual block. [Habib and To's question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/habib2012.1.json) asks for a fixed-parameter algorithm in that cap alone. **The answer is partial.** The [paper](docs/paper.pdf) gives an exact algorithm in the residual taxon count and sharp costs for a family where raising the cap saves hybrids.

## Main results

* Contract a tree-compatible SN-set to a member that dominates it on every pair of outsiders. The optimum at each cap is preserved. Repeating this operation yields the same profile up to relabelling.
* On a residual profile with $p$ taxa, any feasible cap admits a witness with at most $p-1$ hybrids. At most $4p-3$ vertices suffice for an exact search. The running time after polynomial preprocessing is $2^{O(p\log(p+1))}$.
* Suppose each leaf of a binary macro tree represents a module of three taxa requiring all internal resolutions. Use the tree's resolution between distinct modules, and group any pair from one module against each outsider. With $m$ modules, the optimum is $2m$ at cap two and $m+\lceil m/2\rceil$ at cap three. The modules can be paired across intervening side branches. The lower bound $m+\lceil m/(k-1)\rceil$ at cap $k\ge2$ allows arbitrary dense demands across distinct modules.
* On a three-module caterpillar the optimum is four at every cap of at least four. On a four-module caterpillar the optimum is five at every cap of at least five. Grouping into caterpillar clades gives exact values whenever their costs meet the level lower bound.

These module profiles are irreducible and give unbounded $p$ at fixed level.

## Compute a witness

Use Python 3.10 or later from this directory.

```sh
python3 -B checks/solve.py checks/dense.json
python3 -B checks/solve.py checks/macro.json
python3 -B checks/verify.py
```

A [dense input](checks/dense.json) has distinct nonnegative integer `taxa`, a nonnegative integer `cap` and a list of `triplets`. Each row `[a,b,c]` requires $ab\mid c$. Supply at least one resolution of each triple. After reduction the solver enumerates binary networks in topological order. Use this mode on small residual profiles. A [macro input](checks/macro.json) supplies a binary tree of distinct nonnegative integer leaves using nested pairs. Index $i$ represents taxa $3i,3i+1,3i+2$. This mode handles caps through three. At higher caps it tests the caterpillar clades and the cap-three pairing against the level lower bound. It reports an unsupported instance when neither construction proves optimality.

The result is `infeasible` or `optimal`. A returned network lists its root, directed arcs, `[vertex,taxon]` labels, total hybrids and level. The [macro example](checks/macro.json) pairs groups that are siblings in the tree induced by the remaining active modules. Other branches may separate them in the full tree. At cap three this uses six hybrids. Pairing only the original sibling groups would use seven. At cap five the caterpillar construction attains five on this example.

## Proofs and verification

See the [TeX source](docs/paper.tex), [source audit](SOURCE_AUDIT.md), [proof map](docs/FORMALIZATION.md), [Lean project](lean/README.md) and [verification guide](VERIFICATION.md). The [source archive](submission/palomar-submission.tar.gz) and its [checksum](submission/SHA256SUMS) package the manuscript, proofs and checks.
