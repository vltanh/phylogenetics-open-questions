# Exact A-star alignment under ordered Hamming-tolerant bands

**Question** `lu2005.1`
**Outcome** A draft resolution of the algorithmic question

Lu and Huang's CMSA model asks for an optimal multiple alignment
containing ordered gapless bands with a separate Hamming allowance in
each row. The draft gives exact A-star search with induced-pair affine
scoring. The heuristic sums the exact constrained two-row suffix optima
from the current gap modes.

A layer of the search records how many bands have been completed.
Greedy placement from both ends gives a feasible coordinate interval
in each row at every layer. Let $R$ be the maximum, over layers, of
the sum of those interval widths. The number of reachable states in
one layer is at most $2^R(R+1)^R$. Each accepted band resets all
affine histories, which restricts the gap state to the rows that can
move in that layer. The resulting bound is fixed-parameter in $R$.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work audit](docs/SOURCES.md)
- [Draft Lean scope](docs/FORMAL_SCOPE.md) and [standalone pinned Palomar source](submission/palomar-source.tar.gz)
- [Credits](docs/CREDITS.md)

From this package directory, run the standalone prototype checks and
archive check.

```sh
python3 checks/verify.py
python3 checks/package.py --check
```

The checks include negative substitution costs, infeasible instances,
multi-letter approximate bands, purely exact bands and affine
scores from literal induced alignments. The expansion counts use the
same queue order in both searches. Biological benchmarking remains
open. Eight draft Lean targets have explicit proof holes, with
compilation and Comparator evaluation deferred.
