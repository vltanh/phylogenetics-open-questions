# Partial — complete ADCL swap scores on weighted trees

**Question:** `matsen2013-closest-leaf.2` (Matsen, Gallagher and McCoy, 2013).
**Status:** Partial algorithmic contribution; source-reviewed, uncompiled Lean draft.

For a fixed selected reference set, this package evaluates **every one-for-one
exchange exactly**, without constructing a pairwise distance matrix. It combines
the established gain/loss/extra identity with signed cone sums over a centroid
decomposition, sharing sorted query orders across all removal choices.

The original broad question has already received substantial answers in the
literature: [Tamir (1996)](https://doi.org/10.1016/0167-6377(96)00021-1) and
[PARNAS (2023)](https://doi.org/10.1093/sysbio/syad028) give exact tree-median
optimization. The present target is a complete local-search score table. It does
not settle global optimization, bound the number of local-search iterations, or
establish empirical superiority over PARNAS. See [AUDIT.md](AUDIT.md) for the
prior screening note, literature comparisons, and remaining novelty uncertainty.

## Result

Let `N` be the number of tree vertices after subdividing edges at demand and
facility locations, `M ≤ N` the number of distinct demand locations, `F` the
number of permitted unselected insertion locations, and `k` the number of
selected facilities. For `k ≥ 2`, the complete `kF` exchange table takes

\[
O\bigl(N\log N+(M+F)\log^2 N+kF\log N\bigr)
\]

arithmetic/comparison operations and `O((N+M+F) log N)` working storage when
rows are streamed. Here `log N` means `log(2+N)` at small orders. Retaining all
output adds `kF` entries. Rational arithmetic bit costs and reading raw duplicate
demand records are additional. For `k = 1`, rerooted distance sums give a linear
pass; if no insertion locations remain, there are no exchanges.

Generic fast interchange/FastPAM scans the `M × F` customer-candidate pairs in a
complete pass, after nearest-pair preprocessing. Our tree procedure replaces
that cross-product with preprocessing and a term within a logarithmic factor of
the output size. This is an asymptotic comparison of complete passes, not a
benchmark of complete optimization runs.

The implementation handles nonnegative rational edge lengths and demand
weights, zero-length edges, internal demand vertices, restricted facility sets,
duplicate demand records, ties, and all nonempty selected sets. The original
leaf-restricted ADCL problem is a special case.

For each demand `x`, choose a nearest selected facility `a(x)` and a distinct
second facility; let their distances be `r₁(x), r₂(x)`. For removal `m`, write
`Uₘ = {x : a(x) = m}` and `Rₘ = Σ[Uₘ] wₓ(r₂(x)−r₁(x))`. With

\[
H_{A,r}(f)=\sum_{x\in A}w_x\max(0,r(x)-d(x,f)),
\]

the exact cost change is

\[
-H_{U,r_1}(f)+R_m-H_{U_m,r_2}(f)+H_{U_m,r_1}(f).
\]

The algebra is classical; the package's algorithmic focus is the batched tree
evaluation of the global and owner-specific terms. Signed weights are permitted
inside these auxiliary cone evaluations.

## Files

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [paper.tex](docs/paper.tex) | Five-page draft paper and source |
| [checks/tree_swaps.py](checks/tree_swaps.py) | Exact rational centroid implementation and JSON CLI |
| [checks/verify.py](checks/verify.py), [results.json](checks/results.json) | Independent finite checks and recorded counts |
| [lean/TreeSwap](lean/TreeSwap) | Definitions and proof drafts for every numbered paper result |
| [lean/palomar/TreeSwap](lean/palomar/TreeSwap) | Independent Challenge, Solution, comparator, metadata |
| [REVIEW.md](REVIEW.md) | Paper-to-Lean map, proof review, and verification boundaries |
| [STATUS.md](STATUS.md), [AUDIT.md](AUDIT.md) | Remaining work and research audit |
| [SUBMISSION.md](SUBMISSION.md) | Archive and Palomar handoff instructions |

## Run

From this directory, using Python 3.10 or later and only its standard library:

```sh
python3 checks/tree_swaps.py checks/example.json --table
python3 checks/verify.py
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The example's original unnormalized cost is `55`; its best exchange removes
vertex `2`, inserts vertex `1`, and changes cost by `-39/2`. A negative delta
means improvement. `best()` returns the lowest delta even when it is nonnegative;
the CLI's `improves` field identifies a strict improving move.

Input JSON contains `n`, edge triples `[u,v,length]`, demand pairs `[v,weight]`,
`facilities`, and nonempty `selected`. Vertex IDs are `0,...,n−1`. Use integers
or rational strings such as `"3/2"` for exact intended values; decimal JSON
numbers are parsed through Python's binary floating-point type.

## Verification boundary

The checks passed **42,273 exchange scores** over **4,979 selected sets** on
**215 weighted trees**, plus nearest-pair, signed-cone, routing, singleton, and
boundary checks. These are finite tests, not a universal correctness proof.

The Lean source proves the scoring identities under actual finite-set nearest
costs and proves cone aggregation from an explicit structural separator
certificate. Routing follows from Boolean edge cuts; no desired score equality
is assumed. The arbitrary-tree construction of that certificate, depth and
runtime analysis, Dijkstra routine, sorting sweeps, and Python implementation
are outside the formalized scope. The paper states this distinction explicitly.

**No Lean compilation, executed axiom audit, Comparator/NanoDa run, Palomar
registration, or external peer review is claimed.** Static checks confirm
identical shared definitions and all 11 exported theorem signatures, with no
proof-source placeholders. See [REVIEW.md](REVIEW.md).

Research direction: The-Anh Vu-Le. Mathematical development, implementation,
manuscript, and Lean draft: OpenAI ChatGPT agents, GPT-6 Astra Pro.
