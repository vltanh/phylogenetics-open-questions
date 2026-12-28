# Placing a new leaf from trusted quartet queries

**Literature.** Wu, Kao, Lin and You answered Willson’s 1999 question. With correct quartet answers, a query involving the new leaf and three representatives identifies one branch at a separator of the old tree. Repeating this step locates the attachment in logarithmically many queries. Theorem 2 of their 2008 paper reconstructs the tree in $O(N\log N)$ queries and $O(N^2)$ total time. A fixed outgroup also lets the $O(N\log N)$-time rooted-triple algorithm of Brodal et al. operate through quartet queries. [Willson, p. 693](https://doi.org/10.1093/oxfordjournals.molbev.a026151) · [Wu et al., Theorem 2](https://doi.org/10.1186/1748-7188-3-1) · [Brodal et al.](https://cs.au.dk/~gerth/papers/icalp01.pdf)

A nominated edge is certified precisely when its queried sites include every internal endpoint. A nonadaptive batch must therefore query each of the $n-2$ internal vertices of the known old tree. In a batch subject to $t$ arbitrary corrupted answer occurrences, at least $2t+1$ queries per site are necessary and sufficient. Distinct quartets suffice exactly when $2t+1\le n-2$. Willson’s 2001 correction theorem gives the same radius for a complete quartet list on $N=n+1$ leaves. The draft characterizes incomplete batches on a known tree. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Willson’s complete-list result](https://doi.org/10.1093/oxfordjournals.molbev.a003810)

Earlier repository research had recorded the literature resolution without creating a question package. [Earlier research PR](https://github.com/vltanh/phylogenetics-open-questions/pull/309)

## Use and reproduce

The reference implementation accepts an old binary tree as integer vertex pairs and a callable quartet oracle. The oracle must return the old leaf paired with the new taxon. [Python implementation](checks/placement.py)

~~~python
from placement import Placement

tree = Placement([(0, 3), (1, 3), (2, 3)])
edge = tree.place(4, lambda new, a, b, c: 1)
assert edge == (1, 3)
~~~

~~~sh
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
~~~

Independent checks used actual grafted trees to answer queries by four-point distances. They covered 2,352 placements and 10,066 nonadaptive query batches over trees on three to eight old leaves.

## Formal package

Ten public statements compile. The audit checked 188 project declarations and found only standard Lean axioms. The Solution and proof library contain no proof placeholders.

| Paper | Lean coverage |
| --- | --- |
| Theorem 1 | Balanced query existence for arbitrary eligible edges and the unique site distinguishing neighboring attachments. |
| Theorems 2–3 | Exact fixed-batch characterization for a nominated edge or all edges, and internal site count. |
| Theorem 4 | Weighted separation, transcript distance, the ternary Hamming ball criterion and the bound on distinct triples per site. |

The paper derives the quartet interpretation, cherry equality and search complexity. [Palomar files](lean/palomar/QuartetPlacement) · [Credits](docs/CREDITS.md)
