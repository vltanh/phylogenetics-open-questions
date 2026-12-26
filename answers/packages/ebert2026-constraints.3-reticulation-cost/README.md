# Reticulation costs for required and forbidden LCA comparisons

For [ebert2026-constraints.3](https://arxiv.org/abs/2605.03827v3), the cost of a realization is the sum of the positive parts of indegree minus one. The general results optimize this excess in rooted phylogenetic networks under the source paper's degree convention. A vertex with just one child must have at least two parents. The comparisons use unique hardwired least common ancestors (LCAs).

* For an arbitrary input, a bounded search determines the exact minimum or detects infeasibility. A network on `t` labels of excess `b` needs at most `2(t+b)-1` vertices.
* Over feasible inputs with at most `p` distinct pairs in the comparisons, the worst minimum grows as `Θ(p²/log p)`. This holds in each forbidden mode. The lower bound uses `r²` comparison rows on `2r` pairs. Individual optima can be zero.
* For successive layers sharing a focal leaf, explicit constructions attain sharp costs in excess, capped reticulation counts, binary level and extra labels for tree-child or normal networks.

See the [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [source notes](docs/RESEARCH.md), [proof map](docs/FORMALIZATION.md) and [Lean build guide](lean/README.md). The [Comparator configuration](lean/palomar/OrdinalLCA/comparator.json) identifies the formal targets. The support-only asymptotic deduction, binary level argument and nonbinary constructions are among the paper results outside the target list.

## Executable examples

Use Python 3 with the standard library. Widths run from the highest layer to the lowest.

```sh
python3 -B checks/verify.py
python3 -B src/ordinal_layers.py 3 1 4
python3 -B src/ordinal_layers.py 3 1 4 --mode binary --extra-leaves 0
python3 -B src/ordinal_layers.py 3 1 4 --mode capped-normal --cap 3
python3 -B src/ordinal_layers.py 3 1 4 --mode nonbinary-normal
```

The example has excess five and minimum binary level three. At indegree cap three its normal witness needs three reticulate vertices and one extra leaf. Output includes the graph, native rows and converging-path certificates.

The finite search in [finite_cost.py](src/finite_cost.py) is intended for very small instances. Forbidding a pair below itself in weak mode forces ambiguity. The following input needs excess two.

```sh
PYTHONPATH=src python3 -B - <<'PY'
from finite_cost import Problem
p = (0, 1)
problem = Problem([0, 1], [], [(p, p)], mode='weak')
cost, witness = problem.optimum()
print(cost, witness.graph)
PY
```

[blocks.py](src/blocks.py) constructs Boolean comparison profiles and routes a compact model through local blocks. It gives a cost bound. On small examples its output can have more arcs than the input model.
