# Lineage-marginal lower bounds for parental parsimony

For [frohn2026-parental.6](../../../questions/frohn2026-parental.6.json), the local LP uses distributions on a vertex's set of states together with those of its parents. Its objective-preserving projection to Frohn's native relaxation holds under arbitrary indicator pins. On a junction tree the bag LP is exact. An upward pass finds a minimizing assignment and a downward pass gives all conditional minima. At fixed alphabet and bounded width of the supplied elimination order, all single-pin scores take linear work in network size.

For arbitrary width and alphabet size `p`, a tree of scopes and a projection distinguishing each state from its complement compute lower bounds for all the trials in `O(|V|p + |H|)` time with indexed states and current pins `H`. A bound at least as large as a feasible incumbent rules out strict improvement on the trial. A family of networks with unbounded width admits this certificate for every trial despite a strict gap in the native relaxation.

The [paper](docs/paper.pdf), [TeX](docs/paper.tex), [source review](SOURCE_AUDIT.md) and [proof correspondence](docs/FORMALIZATION.md) specify the network and feasibility assumptions. The local bound is polynomial-size at fixed alphabet and can have an unbounded gap even at moral width three. Performance of the full branch-and-bound search on arbitrary networks remains open.

## Evaluating pins

The [implementation](src/lineage_bounds.py) uses the [network container](src/instances.py) with integer states on the leaves and `None` at internal nodes. The native integer comparison assumes a rooted binary tree-child network with an internal root. Run this example from the package directory with `src` on the Python path.

```python
from instances import normal_spines, spine_order, wide_exits
from lineage_bounds import CachedJunction, Problem, factor_bound, projected_bounds

network = wide_exits(7, 6)
bounds = projected_bounds(network, range(128))
assert min(min(pair) for pair in bounds.values()) == 4

example = normal_spines(2)
problem = Problem(example.graph, (0, 1))
tree = CachedJunction(problem, order=spine_order(example))
assert tree.value == 4
assert abs(factor_bound(problem) - 1.5) < 1e-8
v = example.graph.root
exclude, include = tree.branch_scores()[v, 1]
assert tree.pin(v, 1, True) == include
assert tree.pin(v, 1, None) == min(exclude, include)
```

Omit `order` for automatic elimination when the moral graph has width at most two. A supplied order is a permutation of vertex indices. The cost grows exponentially with the largest bag and the alphabet. `labeling()` returns state masks or `None` for infeasibility. `lp_value()` solves the continuous bag model independently.

`pin(v, s, b)` sets or replaces a pin, with `None` releasing it. `branch_scores()` evaluates additional restrictions without changing the cache. A trial contradicting an active pin has value infinity. `conditional_rows()` reports global costs in the order of the cached rows. The local LP accepts pins as triples `(vertex, state, included)`.

`projected_bounds(graph, alphabet, pins, inherited=lower)` returns pairs of exclusion and inclusion lower bounds. Use a certified lower bound for the current node, or omit `inherited` for zero. The projection works directly from the network. `ScopeTree(problem)` uses full state sets on the same links. Its `screen(incumbent, inherited=lower)` returns the bounds and the set of nonimproving trials. Disconnected occurrences can disagree, so these lower bounds need not be attainable. Neither method supplies replacement observations for LP or approximation scores.

## Verification

Install [the pinned dependencies](checks/requirements.txt) in a Python environment, then run

```sh
python3 -B checks/verify.py
python3 -B checks/sync_palomar.py
python3 -B checks/package_submission.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Challenge](lean/palomar/LineageMarginals/Challenge.lean) contains intentional proof placeholders. [Solution](lean/palomar/LineageMarginals/Solution.lean) imports the [proof library](lean/LineageMarginals/Main.lean). The [Comparator configuration](lean/palomar/LineageMarginals/comparator.json) and [alignment](lean/palomar/LineageMarginals/formalization.yaml) list the targets. See the [source archive](submission/palomar-submission.tar.gz) and its [checksum](submission/SHA256SUMS).
