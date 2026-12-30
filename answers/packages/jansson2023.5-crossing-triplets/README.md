# Rooted triplet distance by clade intersections, leaf orders and internal branching

**Partial.** The [paper](docs/paper.pdf) gives exact algorithms for [jansson2023.5](../../../questions/jansson2023.5.json), [jansson2017.4](../../../questions/jansson2017.4.json) and the rooted part of [sand2013.1](../../../questions/sand2013.1.json). The worst-case linear bound for unrestricted rooted trees and the question for unrooted quartets remain open here.

A triple of taxa contributes its product weight if the two induced rooted trees differ. This includes a resolution opposite a fan. The algorithms compute the full profile for matching taxa and arbitrary vertex degree.

| Method | Time in arithmetic operations | Space |
| --- | --- | --- |
| [Crossing clades](checks/triplets.py) | $O(n+K)$ for $K$ overlapping, nonnested clade pairs | $O(n+K)$ |
| [Common order](checks/triplets.py) | $O(n)$ when every clade in either tree is an interval in one order | $O(n)$ |
| [Internal branching](checks/branches.py) | $O(n(1+\eta_T+\eta_S+\min(\tau,\log(n+1))))$ | $O(n)$ |

At a vertex with $b$ internal children, charge $1+b$ if $b>1$ and zero otherwise. The charges sum to $\eta$ for that tree. Read the second depth-first leaf positions in the first tree's order. The length of the longest decreasing subsequence is $\tau$. These parameters can be bounded even with quadratic $K$ and no common order. The [source discussion](RESEARCH.md) explains the unit-weight consequence of a recent rectangle-counting bound and the reduction from inversion counting.

## Computing a profile

In `checks/` use postorder child lists. Leaves have empty lists and indices from zero through $n-1$. Each internal vertex has at least two children whose indices precede its own. The last vertex is the root. Both trees use the same taxon indices. Optional weights are integers or exact `Fraction` values. Unit weights are the default.

```python
from branches import branch_profile
from triplets import Tree, ordered_profile, profile

a = Tree([[], [], [], [0, 1], [3, 2]], 3)
b = Tree([[], [], [], [1, 2], [0, 3]], 3)
counts, crossings = profile(a, b)
assert (counts, crossings) == ((0, 1, 0, 0, 0), 1)
assert ordered_profile(a, b, [0, 1, 2]) == counts
assert branch_profile(a, b) == counts
```

The entries are identical resolutions, conflicting resolutions, first-only resolutions, second-only resolutions and shared fans. Add the conflicts and both single-tree resolutions for distance. `ordered_profile` checks a supplied common order. `branch_profile` accepts `backend="tracks"` for the monotone subsequences and `backend="fenwick"` for the coordinate sweep. The default switches to the sweep if the greedy partition exceeds the logarithmic threshold.

## Proofs and checks

The [proof guide](docs/FORMALIZATION.md) and [statement map](docs/theorem-map.tsv) connect the paper to [Lean](lean/CladeTriplets). Lean verifies the counting identities, combinatorial work bounds and inversion reduction. The paper supplies the data structure analysis, planar extraction of a common order and external time implications. [Local verification](SUBMISSION.md) covers the pinned build, axiom audit, Comparator, proof references and [independent tests](checks/verify.py).
