# Proof map

The [manuscript](paper.pdf) and [Lean library](../lean/SignedParsimony) use the set-valued Hamming objective of Frohn's Proposition 1. The [source audit](../SOURCE_AUDIT.md) identifies the external equivalence to parental trees. Declarations in the library use the namespace `SignedParsimony`. The [Challenge](../lean/palomar/SignedParsimony/Challenge.lean) and [Solution](../lean/palomar/SignedParsimony/Solution.lean) expose the same targets in `SignedParsimonyChallenge`.

## Model

[Defs](../lean/SignedParsimony/Defs.lean) gives rooted networks by finite arc sets on numbered vertices. `Network.Binary` requires acyclicity and root and vertex degree conditions. A single vertex is allowed. A character has values on all natural numbers, of which only observed leaves matter. Feasibility and comparison of lineages use the network vertices. The biological alphabet is a finite set of naturals. A finite alphabet can be numbered, and binary states use zero and one.

[ProgramDefs](../lean/SignedParsimony/ProgramDefs.lean) defines `sourceLineage`, permitting empty internal sets. The predicate `validLineage` includes nonemptiness and is used under tree-child assumptions. Both use `ppsCost` from [Defs](../lean/SignedParsimony/Defs.lean). The atom `one` is fixed. The other atoms carry membership and introduction bits. For capacity rows the right side indexes parent and state pairs, preserving distinct parents with the same state. The change rows charge once for an introduced state.

[UniformDefs](../lean/SignedParsimony/UniformDefs.lean) uses `Fin 3` for metric colors. The cost is an explicit finite sum. All terms are unary penalties or nonnegative multiples of `gap`, the uniform distance. A `Coloring` is a function record. Only atoms in the rows and fees, slack entries for right slots of inequalities, and private path interiors indexed by row, ordered pair, side, orientation and position affect the expression. Restriction to these finite indices and arbitrary extension are inverse for cost purposes. A constant in an edge gives a unary cost, and fixed costs can be absorbed into a dummy unary. [The executable](../src/uniform.py) realizes this graph explicitly.

## Numbered statements

| TeX label | Lean statements and argument |
| --- | --- |
| `lem:source` | `tree_child_nonempty` in `Program` uses `tree_leaf` from `Topology` and capacity monotonicity along each single-parent path. |
| `lem:square` | `metric_extension` and `metric_projection` in `Metric`. The modules `Paths`, `Square`, and `Slack` prove the path bounds and attaining choices, ordered disagreement identity and exact slack filling. A violated row forces a strict excess in the sum of integral costs. |
| `thm:uniform` | `uniform_extension`, `uniform_projection`, `uniform_additive`, `uniform_budget` and `uniform_optimum` in `Uniform`. The lemmas in `Program` and `Ledger` translate the source constraints in both directions. Extension and low-cost projection need only valid leaf labels. `safeDecode` uses the observed singletons and a fixed internal state above the projection threshold. `uniform_additive` bounds its error for any coloring. This decoder, the budget test and existence of optima use a binary network and nonempty alphabet. |
| `lem:size` | `uniform_size` in `Size` bounds the sum of squared row lengths and the fee set. This counts ordered local terms before merging. |
| `thm:tables` | `exact_boundary_tables` in `Tables` gives the fixed-labeling minimum. `common_tables` in `Shape` extracts a labeling from every feasible lineage and chooses one common family of tables. The modules `Topology`, `Components` and `Pieces` prove tree-path uniqueness, component partition, capacity bounds and gluing. |
| `lem:shape` | `table_shape` in `Shape` compares the same pendant feasible domain under exchanged and repeated inputs. |
| `thm:binary` | `binary_boundary_table` in `Binary` uses explicit singleton and paired assignments and propagation of zero charge. `binary_signed_exact` and `binary_budget` in `Signed` use `Pairs`, `TreeTerms` and `HybridTerms` to collect the doubled integral objective. |
| `thm:rules` | `balance_rules` and `negative_pairs_matching` in `Signs` apply `Weights` to express the sign relations through `flipRules` in `StructureDefs`. |
| `cor:classes` | `normal_unbalanced` and `disjoint_balance` in `Routes` exclude shortcuts or propagate equality along paths separating reticulation parents. The formal hypothesis `disjointGalls` uses edge separation. The interpretation for level-one networks follows from the biconnected-component observation in the paper. |
| `thm:balance` | `positive_switch` and `balanced_iff_metric_representation` in `Balance` use absolute edge weights and unary normalization. The `Submodular` argument projects the meet and join inequality through auxiliary minimization and tests its margin at each pair. |
| `thm:ternary` | `ternary_representation` in `Cover` uses `TernaryDefs` and the path bounds to realize arbitrary signed energies pointwise. The sign convention is signed value equal to correction plus minimum metric cost for fixed visible binary colors. |
| `thm:fpt` | `branch_on_vertices` and `branch_on_balance_deletion` in `Branch` transfer fixed terms to unary and constant charges. `deletion_subdivision` in `Subdivision` uses `bipartiteCost` from `SplitDefs` to compare deletion and monochromatic-edge budgets. |

The [paper routes](paper_routes.tsv) record the references inside proof environments. The [audit](../lean/scripts/Audit.lean) obtains the direct Lean dependencies in `lean/.lake/route_deps.tsv`, grouped by the TeX labels in the declaration docstrings. Helpers are traversed up to the next paper result. Computing boundary tables by dynamic programming, translating a balanced energy to capacities, preprocessing by iterative compression, graph size accounting from the local terms, runtime bounds, examples and Python execution lie outside the Lean statements.

## Replay

The [README](../README.md) gives the commands. The [synchronization check](../checks/sync_palomar.py) compares the declarations, import lists, target names, audit and Solution applications. The Challenge imports definitions and Mathlib. Its proof holes specify the targets. The audit instead imports the library and the Solution with proof bodies available. It runs `collectAxioms` on each declaration including private and auxiliary constants, allowing only `propext`, `Classical.choice` and `Quot.sound`.

The [Comparator replay](../checks/comparator.py) uses fresh exports from a local Lake build with the pinned [toolchain](../lean/lean-toolchain) and [manifest](../lean/lake-manifest.json). It requires LeanExport, Comparator, NanoDa and Con-Ron. The kernel checks include NanoDa and verified Con-Ron. The [configuration](../lean/palomar/SignedParsimony/comparator.json) and [metadata](../lean/palomar/SignedParsimony/formalization.yaml) list the compared statements in the same order.
