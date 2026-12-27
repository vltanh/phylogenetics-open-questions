# Mixing of symmetry-corrected walks on leaf-labelled phylogenetic networks

For [vaniersel2026-metropolishastings.10](../../../questions/vaniersel2026-metropolishastings.10.json), the symmetry-corrected random-endpoint chain for the uniform target mixes in polynomial time on simple rooted binary networks at fixed reticulation count. The bound also covers a chain with both vertical proposals on the union of tiers up to a fixed rank.

With fixed positive probabilities for the enabled proposal types, the inverse Poincaré gap is bounded by `2^O(r log(r+2)) (n+r)^3 Γ`, where `r` is the rank or rank cap, `n` the leaf count and `Γ` the largest to smallest target mass ratio. The [paper](docs/paper.pdf) gives an explicit sufficient total variation time, comparisons for pure head and tail proposals with their exceptions, and full-support targets with arbitrarily slow mixing when a proposal edge is missing. The uniform target has `Γ = 1`.

At error one quarter and fixed state space, the worst mixing time over laws of mass ratio at most `Γ` grows linearly in `Γ` whenever every state lacks an incoming neighbor. For the upper bound an initial period of nonlinear decay controls the density error independently of the starting mass. For the lower bound put high mass on a pair chosen using the incoming proposal totals.

The argument uses child-indexed growth words for trees and a choice of many possible leaves for each reticulation endpoint. A split of an intermediate tree identifies the coordinate and the starting tree of a rotation. This bounds the number of coordinate paths charging a state. Moving a marker onto a fresh pendant edge preserves its initially protected host. Counting the available reverse moves bounds the concentration of the resulting paths. A short route through a ladder handles the range with too few leaves for disjoint label blocks.

Read the [TeX source](docs/paper.tex), [source audit](SOURCE_AUDIT.md), [formal proof map](docs/FORMALIZATION.md), [Challenge](lean/palomar/FixedTierMixing/Challenge.lean), [Solution](lean/palomar/FixedTierMixing/Solution.lean), [Comparator configuration](lean/palomar/FixedTierMixing/comparator.json) and [formalization metadata](lean/palomar/FixedTierMixing/formalization.yaml).

## Sampling

Run from the package root with Python 3.10 or newer. The [source walk](source_walk.py) takes the leaf count, initial rank and number of proposals. It targets the uniform topology law using integer acceptance tests. Without a rank cap, it proposes rSPR at the given rank. With a cap, it chooses rSPR, birth and death with equal probabilities. An invalid proposal is a hold.

```sh
python3 -B source_walk.py 3 1 50 --seed 42
python3 -B source_walk.py 3 1 50 --max-rank 2 --seed 42
```

The [auxiliary walk](local_walk.py) uses distinct-neighbor proposals on network multigraphs. Its last positional argument counts visits to the simple tier after the start. The output records the underlying step count as well.

```sh
python3 -B local_walk.py 3 1 5 --seed 42
```

In the JSON output, `arcs` are directed pairs of indices into `kinds`. Kind codes start with 0 at the stem tip, 1 at a tree vertex, 2 at a reticulation and 3 at a leaf. The second leaf entry is its label. The examples show trajectories. The error guarantee uses equation (1) of the paper.

## Verification

```sh
python3 -B checks/verify.py
python3 -B checks/sync_palomar.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
```

[Recorded results](checks/results.json) correspond to the [finite checks](checks/verify.py). These enumerate small tiers, retain proposal multiplicities, compare group orders with vertex permutations, verify rational transitions, reconstruct the ladder and test placements on enlarged networks. The [tree tests](checks/growth.py) compare final arc sets under a coordinate change and recover starting trees from marked intermediate splits.

Lean proves the finite comparison and mixing theorems under explicit sampling, display and staging conditions. It proves the tree coding bijection, the local coordinate paths, bounds on unsafe leaves, protection of marker hosts and local legality of pendant edits. The application of those conditions to the full topology quotient, including the choice of histories and the small-tier ladder, is a mathematical argument in the manuscript. The [proof map](docs/FORMALIZATION.md) specifies that boundary and the local tools needed for Comparator.

Leo van Iersel, Remie Janssen, Mark Jones, Yukihiro Murakami and Christopher Reichling posed the question. The-Anh Vu-Le directed the research. The package uses Apache-2.0.
