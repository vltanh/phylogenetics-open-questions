# Rooted triplet distance via sparse clade intersections and common leaf orders

[The paper](docs/paper.pdf) gives partial answers to [Jansson et al.](../../../questions/jansson2023.5.json), [Jansson and Rajaby](../../../questions/jansson2017.4.json) and the [rooted part of Sand et al.](../../../questions/sand2013.1.json). For rooted trees of arbitrary degree on n common leaves, the weighted triplet profile takes O(n+K) arithmetic operations and space, where K counts overlapping nonnested clade pairs. A common leaf order gives linear time and space even for quadratic K. Strict inversion counting reduces to exact binary caterpillar distance in linear additional time.

A common order makes every clade of either tree an interval. Opposite caterpillars illustrate why this helps. Almost half the possible internal clade pairs cross, yet an interval sweep counts all the conflicts in linear time. The unrestricted linear-time question and the unrooted quartet question remain open here.

## Computing a profile

In [triplets.py](checks/triplets.py), use a postorder array with empty child lists for taxa 0 through n−1. Each internal vertex has at least two children of smaller index. The final vertex is the root. Both trees use the same taxon indices. The optional weights are nonnegative integers or exact `Fraction` values. A distinct triple contributes the product of its weights. The default is unit weight.

`profile` returns the profile and K. `ordered_profile` takes an order, checks both interval conditions and returns the profile. The entries represent identical resolutions, conflicts, first-only resolutions, second-only resolutions and common fans. Add conflicts and both single-tree resolutions for distance.

```python
from triplets import Tree, ordered_profile, profile

a = Tree([[], [], [], [0, 1], [3, 2]], 3)
b = Tree([[], [], [], [1, 2], [0, 3]], 3)
assert profile(a, b) == ((0, 1, 0, 0, 0), 1)
assert ordered_profile(a, b, [0, 1, 2]) == profile(a, b)[0]
```

## Proof guide

* [Sparse](lean/CladeTriplets/Sparse.lean), [Arithmetic](lean/CladeTriplets/Arithmetic.lean), [Moments](lean/CladeTriplets/Moments.lean) and [Paths](lean/CladeTriplets/Paths.lean) give the counting formulas and bound the path visits in Theorem 4.
* [Comb](lean/CladeTriplets/Comb.lean) and [Inversions](lean/CladeTriplets/Inversions.lean) establish the reduction in Proposition 5. Corollary 9 applies [Kempa and Kociumaka, Theorem 1.3](https://arxiv.org/pdf/2503.21049v2#page=6). It gives a conditional consequence for packed binary dictionary matching.
* [Sweep](lean/CladeTriplets/Sweep.lean), [Overlay](lean/CladeTriplets/Overlay.lean), [Profile](lean/CladeTriplets/Profile.lean) and [Work](lean/CladeTriplets/Work.lean) give the partition updates, profile and amortized bound for Theorem 8. [Results](lean/CladeTriplets/Results.lean) identifies the order reversal by its clades.

Lean proves the weighted strip and moment identities, path incidence bound, stable caterpillar construction and inversion formula, cut recurrences, weighted merge formula, stack bound and forward and reverse sweep identities. The paper supplies the data structure costs, planar embedding reduction, extremal examples and dictionary matching implication.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The [comparison targets](lean/palomar/CladeTriplets/comparator.json) correspond to the [statement map](lean/palomar/CladeTriplets/formalization.yaml). The independent Challenge supplies the statements. The Solution imports the proofs.

From the package directory, use Python 3 and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
cd lean
python3 -B scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```

[The finite tests](checks/verify.py) use direct descendant sets and triple enumeration on small hierarchies. They compare every crossing moment, exercise common orders and exact rational weights, test tied arrays and permutations, and check reversed caterpillars with a dense incompatibility graph. The [recorded output](checks/results.json) reports the enumerations for the sparse algorithm.
