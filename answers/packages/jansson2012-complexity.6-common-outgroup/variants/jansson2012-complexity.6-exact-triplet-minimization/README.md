# Minimum-triplet supertrees in O*(3^n) time

A deterministic algorithm detects inconsistent rooted triplets or constructs a tree minimizing additional displays in $O^*(3^n)$ time and $O^*(2^n)$ space. For $p$ input triplets with pairwise disjoint supports, the time bound is $O^*(23^p 3^{n-3p})$. The finite work sum is submultiplicative under unions of taxon sets.

Exact optimization on arbitrary rooted triplet input, allowing multifurcations. This result leaves the polynomial approximation question to the separate analysis of the additional-triplet objective.

A triplet `[a, b, z]` specifies the unordered close pair $a,b$ and the third label $z$. The solver uses labels from zero through $n-1$ and accepts multifurcating witnesses.

```python
from checks.minis import solve

r = solve(7, [(1, 2, 0), (1, 3, 0), (4, 5, 0), (4, 6, 0)])
assert (r['total_triplets'], r['additional_triplets']) == (15, 11)
assert not solve(3, [(0, 1, 2), (0, 2, 1)])['consistent']
```

The [paper](docs/paper.pdf) gives the algorithm and packing bound. See the [proof map](docs/FORMALIZATION.md), [verification instructions](VERIFICATION.md), [Lean project](lean/) and [comparator configuration](lean/palomar/TripletMin/comparator.json).
