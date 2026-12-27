# Local tree embeddings without an aspect ratio bound

**Partial answer to `abraham2007.1`.** Let $4\le k\le n$, $\varepsilon\ge0$ and $h=\lceil\log_{k-2}n\rceil$. Suppose every $k$-point subset admits tree distortion at most $1+\varepsilon$. For every $R>2$ a single weighted tree has distortion at most $(1+3h\varepsilon(R+1)^{n-2})R/(R-2)$. For $0<x<1/3$ with $3h\varepsilon\le x^{n-1}$ this gives $(1-x^2)/(1-3x)$. Zero error gives an isometry. One-point unions inherit the maximum stretch of their pieces.

The distortion bound tends to one uniformly over aspect ratios at fixed $n$. Its error can scale as $\varepsilon^{1/(n-1)}$, which falls short of the proposed $(1+\varepsilon)^{O(\log_k n)}$ bound. For $0\le\varepsilon\le1$ the proposed order holds on one-point unions when pieces of size greater than $k$ have uniformly bounded aspect ratio.

[Mathematical note](docs/paper.pdf) · [TeX](docs/paper.tex) · [Exact examples](check.py) · [Lean statements](lean/palomar/MetricPieces/Solution.lean)

## Why separate the scales?

On a subset of diameter $D$ the local witnesses give a tree with distances between $d$ and $d+3h\varepsilon D$. Dividing by the minimum distance costs the aspect ratio. To avoid this, redirect close points to representatives until the surviving points are separated both at the scale of the diameter and relative to the total displacement of a cross pair. Use the additive estimate on the representatives. Recurse inside their fibres and join the trees at the representatives.

For a pair in distinct fibres, let $A$ be the sum of the distances to the representatives and $U$ the distance between them. The separation gives $RA\le U$. With stretch $B$ on the representatives and $L$ inside fibres, the new path has length at most $LA+BU$. The original distance is at least $U-A$, so $BR\le L(R-2)$ suffices at every step.

The question comes from [Abraham et al., Section 1.3](https://doi.org/10.1145/1281100.1281110). Their [Theorem 4.3](https://ac.informatik.uni-freiburg.de/publications/publications/podc07.pdf#page=9) gives the additive estimate up to an absolute factor. The proof here follows their chain argument with explicit constants.

## Verification

Lean starts from normalized tree witnesses on every subset of exactly the specified size. It proves the additive table estimate, the separation argument, the gluing inequality, the aspect ratio reduction, the global stretch formulas and the exact case. The witnesses are distance tables with the four-point property. The graph interpretation uses Buneman’s theorem. Rescaling, the graph block example and the asymptotic comparisons are in the manuscript.

The tests use Python 3.10 or later with assertions enabled. They construct rational path metrics with a cyclic perturbation, check local witnesses, apply the representative construction and test all ordered quadruples. The nested examples have distinct distance scales.

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [Challenge](lean/palomar/MetricPieces/Challenge.lean) provides independent statement placeholders for the [comparator](lean/palomar/MetricPieces/comparator.json). The audit covers the library and Solution.

| Declaration in `MetricPiecesChallenge` | Mathematical note |
|---|---|
| `packing` | Lemma 3, separation and displacement |
| `tree_join` | Section 4, tree condition for the joined table |
| `combine` | Section 4, cross distances and stretch |
| `exact_join` | Corollary 5, the one-point join step |
| `spread` | Theorem 1, conversion on bounded aspect ratios |
| `stretch` | Theorem 4, cross-pair inequality |
| `reduction` | Theorem 4, reduction to separated subsets |
| `universal` | Theorem 1, global estimate from an additive bound |
| `local_small` | Lemma 2, restriction of local witnesses |
| `additive` | Lemma 2, one-sided approximation on every subset |
| `local_global` | Theorem 1, bound for arbitrary R greater than two |
| `rate` | Theorem 1, choice of R in terms of x |
| `exact_local` | Theorem 1, exact case |
