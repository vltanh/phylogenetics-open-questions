# Temporal hybridization of nonbinary trees parameterized by rank

For an arbitrary finite profile of rooted trees on a common leaf set, a minimum-rank temporal tree-child network within budget $k$ can be found in $2^{O(k\log(k+2))}L^{O(1)}$ time for explicit input length $L$. The algorithm reports infeasibility when there is no witness. This is a **Claimed** answer to [Dagstuhl 19443, Section 5.1, item 5](https://doi.org/10.4230/DagRep.9.10.134), catalogue identifier `bordewich2020.6`.

Display is by refinement. No bound on the input outdegree or number of rows is needed. Rank counts reticulation vertices for binary networks and sums excess indegrees for multiparent networks, following [Borst et al., Sections 2.2 and 5](https://doi.org/10.1007/s00453-022-00946-8).

## Method

After shared siblings are deleted, order labels by inclusion of their cluster signatures. The algorithm partitions the labels into ordered sides with a nested-cluster condition. A feasible profile with at least two labels remaining has at most $5k+125k^2$ sides in the computed partition. Some feasible first move is near a side end. A monotone sweep tests possible donor positions, and only the cheapest cover for each label needs a recursive call.

The [Lean development](docs/FORMALIZATION.md) verifies graph reconstruction, exact search, minimum rank and the work bound $(n+1)^3(k+2)^{22(k+1)}$ for search nodes plus sweep fuel. The [paper](docs/paper.pdf) gives the bit-time analysis. The separate one-tape simulation corollaries require a polynomial-overhead implementation hypothesis. See the [scope report](docs/REPORT.md).

## Example

Use frozen sets of nonnegative integer labels, proper nonsingleton clusters, laminar rows and profiles. This profile requires a cherry with the same center and each of the other leaves in a different row.

```python
from algorithm.temporal import search

labels = frozenset(range(4))
profile = frozenset(frozenset([frozenset([3, i])]) for i in range(3))
root, times, arcs = search(labels, profile, 2, binary=False)
assert len(arcs) + 1 - len(times) == 2
assert search(labels, profile, 2, binary=True) is None
```

The [solver](algorithm/temporal.py) returns `None` or a root, a vertex-to-time map and an arc set. It assumes well-formed inputs. Run `python3 -B checks/verify.py` for comparisons with direct search and exhaustive switching checks.

## Materials

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Proof map](docs/FORMALIZATION.md), [statement table](docs/theorem-map.tsv) and [verification](docs/VERIFICATION.md)
- [Lean project](lean/README.md) and [Comparator configuration](lean/palomar/TemporalRefinement/comparator.json)
- [Standalone archive](submission.zip), [checksum](submission.sha256) and [manifest](MANIFEST.sha256)

The archive contains the paper, solver, checks, manifest and Lean project. From its extracted source tree, run `python3 -B checks/package.py --write --destination ../bundle` to reproduce the release outside the tree.
