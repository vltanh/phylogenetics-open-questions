# Minimum-vertex DAGs and networks realizing LCA constraints

**Claimed resolution of `lindeberg2026.4`.** On the feasible relations constructed from a graph without isolated vertices, the smallest DAG, single-root network and rooted tree all have exactly twice the graph order plus its chromatic number plus one vertices. Deciding the vertex budget is NP-complete for both models in the question. This remains true with four allowed internal vertices and a planar comparison graph of maximum degree four.

The exact value is complete for polynomial-time functions with logarithmically many NP queries, under metric reductions. On this family a subcubic comparison graph or a budget of three internal vertices admits a linear-time solution. An exact constructive algorithm on any relation is fixed-parameter tractable in the number of supported two-element pairs.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact Python solver](algorithm/realization.py) and [independent checks](checks/check.py)
- [Source and attribution](SOURCES.md), [checks and open proofs](VERIFICATION.md), [standalone build instructions](SUBMISSION.md)

Lindeberg et al. posed this question and proved polynomial-time feasibility. Jansson, Lemence and Lingas proved the earlier tree-only coloring reduction with four rooted triplets per edge. The manuscript extends the lower bound to arbitrary DAGs, requiring only two comparisons per edge, and gives an independent constructive optimum algorithm. The network convention permits hybrid leaves and unrestricted outdegree. The constructed witness tree has no hybrid leaves.

From the package root run `PYTHONDONTWRITEBYTECODE=1 python checks/check.py`. In Python, call `algorithm.realization.minimum(n, relation, network=True)` with integer labels from 0 through n−1, and represent a singleton x by (x,x). The output is an optimum size and a list of arcs directed from ancestor to descendant, or None if there is no realizing graph.
