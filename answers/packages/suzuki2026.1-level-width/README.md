# Width and the complexity of support network level minimization

[Question](../../../questions/suzuki2026.1.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Sources](docs/RESEARCH.md) · [Standalone archive](SUBMISSION.md)

Level Decision and exact Level Minimization are W[1]-hard in input treewidth or scanwidth, even for binary networks with a supplied topological order and its cutwidth included in the parameter. A reduction from Unary Bin Packing equates the base level with the minimum peak bin load and gives cutwidth at most $2p+4$ for $p$ bins. Under ETH there is no $f(w)n^{o(w/\log(2+w))}$ exact algorithm for either width $w$.

Exact optimization belongs to XP. Decision is FPT in input width plus the level threshold. An FPT approximation scheme uses width and inverse precision. Even at treewidth two and scanwidth at most five the optimum is unbounded.

## Try the reduction

Run from this directory with Python 3.10 or later. The vertex identifiers in [the construction](src/bin_packing.py) give a topological order.

```sh
PYTHONPATH=src:checks python3 -B - <<'PY'
from bin_packing import construct
from verify import level

network = construct([3, 2, 1], 2)
assignment = (0, 1, 1)
support = network.lift(assignment)
vertices = {v for edge in network.arcs for v in edge}
assert network.trace(support) == assignment
assert level(vertices, support) == network.load(assignment) == 3
PY
python3 -B checks/packing.py
python3 -B checks/verify.py
```

The [packing tests](checks/packing.py) derive allowed supports independently from degrees and compute blocks with a depth-first search. The [profile implementation](src/level_profiles.py) evaluates supplied finite transition tables. The monadic second-order translation and the construction of the decomposition automaton are mathematical arguments in the paper.

Takatora Suzuki posed the question. The-Anh Vu-Le directed the research.
