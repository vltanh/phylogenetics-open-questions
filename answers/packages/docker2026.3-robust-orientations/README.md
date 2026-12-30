# Uniform subdivision and robust st-orientations

The [paper](docs/paper.pdf) answers [docker2026.3](../../../questions/docker2026.3.json), Question 3 of [Döcker and Linz](https://arxiv.org/abs/2608.28654). For each fixed $q\ge2$, deciding whether a graph admits an $st$-orientation that stays acyclic after every simultaneous reversal of exactly $q$ distinct arcs is NP-complete, even on simple bipartite graphs of maximum degree three. The terminals are prescribed and their source and sink conditions apply before reversal. The same hardness holds for at most $q$ reversals.

Replace each edge of a cubic instance by a path of length $\ell$ with $q/2<\ell\le q$. Non-transitive $st$-orientations correspond bijectively to solutions. Choosing the largest even $\ell\le q$ gives a bipartite graph. The [proof guide](docs/FORMALIZATION.md) explains the reversal laws for general budgets, the hypotheses for padding a reversal set and the walk criterion for checking an orientation.

## Check a proposed orientation

Use Python 3.11 or later with the standard library. The [input](examples/triangle.json) is a JSON list of directed edges `[tail, head]` with scalar vertex labels. Each list position is a distinct edge. The [test](code/robust.py) reports acyclicity after all eligible reversal sets. Initial acyclicity and the prescribed source and sink must be checked separately for an $st$-orientation.

```sh
python3 -B code/robust.py examples/triangle.json 3
python3 -B code/robust.py examples/triangle.json 3 --at-most
python3 -B checks/verify.py
```

The triangle passes the exact test because reversing all edges preserves acyclicity. It fails the bounded test since one long arc closes a cycle when reversed.

See the [source discussion](RESEARCH.md), [Lean statement map](docs/theorem-map.tsv) and [verification instructions](SUBMISSION.md). The complexity conclusions use the cubic hardness result in [Theorem 4.6](https://arxiv.org/pdf/2608.28654v1), the finite graph proofs and the search analysis in the paper.
