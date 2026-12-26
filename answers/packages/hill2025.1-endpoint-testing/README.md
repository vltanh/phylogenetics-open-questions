# Sharp endpoint testing for two-leaf species trees with variable rates

The [manuscript](docs/paper.pdf) gives the optimal locus order for distinguishing two specified heights from their scaled gene-tree heights with a known common rate law. A strictly positive Lipschitz density on a compact positive rate interval yields a logarithmic improvement over the quadratic locus bound. Both likelihood comparison and a clipped score attain this order.

A fixed finite Jukes–Cantor locus length yields the quadratic order at fixed baseline height. Run `python -B checks/verify.py` to replay the numerical comparisons. The [TeX source](docs/paper.tex), [source and verification report](docs/REPORT.md), and [credits](docs/CREDITS.md) accompany the manuscript.
