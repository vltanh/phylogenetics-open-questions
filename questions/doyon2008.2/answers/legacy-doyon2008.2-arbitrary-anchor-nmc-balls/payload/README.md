# Exact neighborhoods around arbitrary gene-tree reconciliations

**Question:** `doyon2008.2` — efficient exploration within NMC distance of
an arbitrary given reconciliation. The anchor need not be the minimum map.

This package computes the exact distance histogram and enumerates every map
in a requested ball once. It retains productive child-cell/distance choices;
the enumerator constructs no complete map outside the ball. Its polynomial
preprocessing and working space are independent of the number of outputs.
After preprocessing, full mappings have linear delay in the number of gene
vertices. The output order is a grammar order; successive outputs need not
be adjacent NMC edits.

## What is proved

The Lean model spells out the finite binary species topology, labelled gene
tree, LCA and leaf conditions, actual species cells, forced-duplication
covering chains, and all-ancestor constraints. Anchor assignments are passed
separately to actual child positions, even when rooted subtree values coincide.

| Draft result | Lean declaration |
|---|---|
| Local and global ancestry agree | `GDLCount.Tree.global_iff_local` |
| Anchored weighted recurrence counts global maps | `NMCBalls.Tree.dp_eq_specification` |
| Exact sphere histogram | `NMCBalls.histogramAt_coeff` |
| Exact cumulative ball count | `NMCBalls.histogram_budget` |
| Distance at most gene vertices × species cells | `NMCBalls.distance_bound` |
| Histogram vanishes beyond that bound | `NMCBalls.histogram_coeff_eq_zero` |
| Unique productive root decomposition | `NMCBalls.sphere_iff_unique_production` |
| Exactly one valid trace per sphere or ball map | `NMCBalls.sphere_iff_unique_trace`, `NMCBalls.ball_iff_unique_trace` |
| Positive coefficients are exactly productive states | `NMCBalls.positive_iff_trace` |

All nine core modules, the umbrella module, and the eight Palomar Solution
statements compiled with Lean **v4.37.0-rc1** and matching Mathlib. A
14-declaration axiom audit found only the standard `propext`, `Classical.choice`
and `Quot.sound`. The proof modules and Solution contain no `sorry` or custom
axiom. Challenge placeholders are deliberate submission scaffolding.
The complete clean sandboxed Comparator check **passed** for all eight targets,
including statement equality, permitted axioms, Lean and NanoDa kernels.
The [accepted report](docs/comparator-ci-report.json) is from
[run 46281195449](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281195449/job/141403523664),
commit `83b79c8f807d9a9c775f43b3245e1ac9e613b872`. The subsequent Python
state-indexing correction leaves the Lean sources unchanged; the full BFS
self-test was rerun successfully after that correction.

The shortest-path characterization of the additive NMC distance is **prior
work**, Theorem 2 of Doyon–Chauve–Hamel (2008/2009). It is cited, not newly
proved here. The formalization proves exact counts and unique enumeration
for the explicit additive statistic. The original-model application uses a
valid anchor, the LCA-pinned root, and no ancestral stem. The algorithm's
resource analysis and independently checked Python implementation are
outside Lean. No human review or exhaustive novelty certification is claimed.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: aligned six-page draft.
- `docs/FEASIBILITY.md`: source and scope audit.
- `lean/GDLCount/`: reused concrete model and finite-sum infrastructure.
- `lean/NMCBalls/`: anchored recurrence, counting proof and explicit trace proof.
- `lean/palomar/NMCBalls/`: Challenge, Solution, Comparator configuration and
  `formalization.yaml` v0.4 metadata. Challenge imports only shared pure
  definition modules, with no custom result theorems.
- `lean/scripts/Audit.lean`: public theorem axiom audit.
- `lean/scripts/sync_challenge.py`: checks exact wrapper statements.
- `checks/nmc_balls.py`: exact histogram and lazy enumerator.
- `checks/cell_model.py`: concrete input/cell utilities reused from the
  duplication/loss counting package.

## Reproduce

From `lean/`, with the pinned toolchain and dependencies installed:

```sh
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/NMCBalls/comparator.json --json
```

From this directory:

```sh
python checks/nmc_balls.py --self-test
python checks/nmc_balls.py \
  --species '[[[["A","B"],"C"],"D"],"E"]' \
  --gene '[[[["A","A"],"B"],"D"],"E"]' \
  --radius 2 --enumerate
```

To select any other valid anchor, pass `--anchor` as a JSON array in gene
preorder. Each cell is `["010", "v"]` for a species vertex, or
`["010", "e"]` for the edge entering that vertex; the empty path names the
species root. The first output line reports the actual anchor and histogram;
subsequent lines stream maps. If omitted, the anchor is the minimum map.

The independent checks construct complete NMC graphs from valid vertex
assignments and compare shortest-path distances, histogram coefficients,
ball membership and output uniqueness. They passed for every one of 37
anchors across four spaces of sizes 1, 6, 16 and 14: **147 ball queries and
1,153 output comparisons**. They include identical subtrees assigned unequal
anchor cells and an enormous binary radius, which is safely clipped by the
proved structural bound.

## Resource bound

Let `m` be gene vertices, `q` species cells, and `R = min(K, m*q)`. Naive
coefficient evaluation uses `O(m*q^2*(R+1) + m*q*(R+1)^2)` integer operations.
Productive-choice preprocessing and storage are bounded by
`O(m*q^3*(R+1)^2)`. Counts have at most `1 + m*log₂(q)` bits. Enumeration uses
an additional `O(m)` stack/assignment space and `O(m)` word operations between
explicit outputs, including output copying. Printing path strings costs their
actual length. These are implementation bounds, not Lean runtime theorems.
