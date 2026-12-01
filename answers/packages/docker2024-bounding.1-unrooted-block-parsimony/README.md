# Spanning-tree bounds for softwired parsimony

Primary question: **`docker2024-bounding.1`** (unrooted networks). The same result also addresses **`.2`** (nonbinary networks).

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean project](lean/) · [Reference algorithm](checks/solver.py) · [Research and source record](RESEARCH_LOG.md)

## Result

For every finite connected unrooted phylogenetic network whose blocks have cycle rank at most `k`, **every displayed tree has unit-cost parsimony at most `(k+1)` times the softwired optimum**. The factor is sharp even for binary unrooted networks and one binary character. There is no bound on the number of taxa, character states, blocks, or alignment length.

The proof also gives the source's reticulation-per-block factor for **rooted nonbinary networks**, including arbitrary indegree. That directed parameter must be distinguished from the unrooted block cycle rank.

The same factor holds for:

- Separate-tree and common-tree alignment objectives.
- Nonnegative integral site weights.
- Wildcard missing states and nonempty ambiguity sets, with ordinary unit state-change costs.

The underlying graph statement is stronger. If `S` is a spanning connected reference subgraph, `T` is any target subgraph, and `d_B = |(T \ S) ∩ E_B|`, then every coloring `x` satisfies

`score(T,x) ≤ Σ_B (d_B + 1) score(S ∩ E_B,x)`.

A block with no reference changes contributes zero, regardless of its size. The proof uses literal graph walks and fundamental cycles to establish this fact.

## Algorithm

`checks/solver.py` constructs one spanning tree and evaluates it by a unit-cost Sankoff dynamic program. It returns that tree, attaining vertex assignments, and an integer interval containing **both** softwired objectives. It does not enumerate switchings.

```python
from checks.solver import approximate, binary_ladder

vertices, edges, allowed, good, bad = binary_ladder(5)
result = approximate(vertices, edges, [allowed], states=(0, 1))
print(result["level"], result["lower"], result["upper"])
```

The mathematical algorithm uses `O(|V|+|E|+L*c*|V|)` operations with unsorted adjacency lists and `O(c*|V|)` working space per character. The deterministic reference implementation additionally sorts adjacency lists and vertex identifiers. It is reference code, not a production library or a Lean-extracted executable.

## Formal scope and verification status

**All 21 Lean targets passed the pinned build, axiom audit, and local Comparator.** Local Comparator used the default Lean kernel with NanoDa disabled. The shipped configuration enables NanoDa. Both axiom audits report only `propext`, `Quot.sound`, and `Classical.choice`.

The Lean source provides:

| Mathematical step | Formal declarations |
| --- | --- |
| Loop erasure and graph-path state propagation | `Walk.exists_path`, `walk_equal_of_unchanged` |
| Fundamental cycles and explicit spanning-block connectivity | `edge_connected_in_piece`, `lift_piece_walk` |
| Inactive pieces remain inactive | `changed_piece_nonempty`, `zero_piece_transfer` |
| Exact local and global edge accounting | `local_exchange_bound`, `piecewise_ratio`, `coloring_ratio` |
| Native SimpleGraph tree cardinality and graph rank budgets | `spanning_tree_complement_card`, `graph_exchange_budget`, `certified_block_soft_ratio` |
| Nonbinary target-head injection into actual indegree-two-or-more vertices | `switching_piece_budget`, `switching_soft_ratio` |
| Minima, zero optima and allowed-state sets | `parsimony_ratio`, `soft_interval` |
| Weighted separate-tree and common-tree alignments | `alignment_ratio`, `independent_le_common`, `common_alignment_ratio` |
| Concrete uniform fan graphs, connected witnesses and exact scores `1,q` | `fan_good_spans`, `fan_bad_spans`, `fan_exact_scores`, `fan_sharp_family` |

All numbered paper results match these finite-incidence statements. **Ordinary maximal-block construction, the incidence/native-block cardinality identification, display/suppression correspondence, rooted-DAG switching connectivity, the sharper cubic-ladder topology, and operation counts remain explicit paper/implementation bridges.** The formalization does not disguise these bridges as a parsimony inequality hypothesis.

The independent Challenge imports only Mathlib and contains theorem-free copies of all definitions. The Solution proves the same 21 target statements using the library. The Challenge has 21 deliberate theorem placeholders. The library and Solution supply complete proofs.

## Checks

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
```

The exact checks cover 45 connected graphs, 160 spanning trees, 278 block restrictions, 450 binary/ternary ambiguity instances, 1600 DP-vs-exhaustive comparisons, 800 coloring transfers, 12 sharp cubic ladders and 13 sharp fans. The proofs are uniform; these finite checks are supplementary evidence.

To reproduce the pinned build and axiom audit, run

```sh
cd lean
lake exe cache get
lake build
lake env lean -j1 scripts/Audit.lean
```

Use Lean `v4.37.0-rc1` with the dependency commits in `lean/lake-manifest.json`. The Palomar project path is `drafts/docker2024-bounding.1-unrooted-block-parsimony/lean`. Run `lake comparator --config=palomar/BlockParsimony/comparator.json` from `lean/` in an environment with NanoDa installed.

## Attribution and remaining questions

Döcker, Linz and Wicke (2024) proved the rooted binary bound and posed the unrooted/nonbinary extensions. The source's original bound is credited, not claimed as new. The gap extension uses wildcard states; APX-hardness of the common-tree problem with gaps is compatible with this constant-factor result.

The older FTMPPN question about adding optimal HGT edges to a supplied tree remains open here. This package scores a supplied network. Arbitrary substitution cost matrices, edge-weighted changes, indel-history objectives and parental parsimony are outside its claims.

This is an AI-assisted research draft prepared with OpenAI Codex / GPT-6 Astra Pro. External mathematical and publication-priority review are outstanding.
