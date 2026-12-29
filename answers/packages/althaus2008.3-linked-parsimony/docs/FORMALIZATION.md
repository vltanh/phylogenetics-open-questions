# Proof map

The [paper](paper.pdf) uses a switched tree for each site and each parental bit vector. The [library](../lean/LinkedParsimony) works in `LinkedParsimony`. [Challenge](../lean/palomar/LinkedParsimony/Challenge.lean) and [Solution](../lean/palomar/LinkedParsimony/Solution.lean) share the definitions in [Interface](../lean/LinkedParsimony/Interface.lean) under `LinkedParsimonyChallenge`. The [synchronizer](../lean/scripts/sync_palomar.py) derives that module from the library definitions and copies the proof bodies with the corresponding namespace. Challenge alone has placeholders.

| Paper | Target | Content |
| --- | --- | --- |
| `lem:parent` | [`selected_parent_reaches_root`](../lean/LinkedParsimony/Structure.lean) | Strict topological predecessor descent reaches zero. |
| `lem:size` | [`binary_vertex_count`](../lean/LinkedParsimony/Structure.lean) | The incoming and outgoing degree sums give the total size. |
| `thm:tree` | [`message_characterization`](../lean/LinkedParsimony/Trees.lean) | The recursive message is attained and bounds every literal labelling. |
| `thm:columns` | [`column_elimination`](../lean/LinkedParsimony/Minimum.lean) | Independent site minima commute with optimization of the switching penalty. |
| `thm:transform` | [`transform_exact`](../lean/LinkedParsimony/Transform.lean) | Splitting on a bit gives the dense minimum exactly. |
| `thm:transform` | [`transform_work_exact`](../lean/LinkedParsimony/Transform.lean) | The table recurrence counts coordinate outputs. |
| `thm:transform` | [`fast_step_exact`](../lean/LinkedParsimony/Transform.lean) | Adding the emission preserves the transform identity. |
| `thm:history` | [`forward_characterization`](../lean/LinkedParsimony/Histories.lean) | The optimum ending at each endpoint is attained. |
| `thm:history` | [`all_histories_optimum`](../lean/LinkedParsimony/Histories.lean) | A final minimization selects a history. |
| `cor:prune` | [`trace_lower_bound`](../lean/LinkedParsimony/Histories.lean) | Emissions bound the trace from below for nonnegative transition fees. |
| `cor:prune` | [`safe_pruning`](../lean/LinkedParsimony/Histories.lean) | A strict lower bound above an incumbent excludes a candidate. |
| `thm:triangle` | [`subdivision_iff_triangle`](../lean/LinkedParsimony/Structure.lean) | The directed triangle inequalities characterize domination of every walk by the direct arc. |
| `ex:nonmetric` | [`nonmetric_subdivision_counterexample`](../lean/LinkedParsimony/Structure.lean) | A nonmetric entry exceeds the cost through a third state. |
| `thm:bounded` | [`simple_walk_replacement`](../lean/LinkedParsimony/Subdivision.lean) | Removing repeated states preserves endpoints without increasing the cost. |
| `thm:bounded` | [`bounded_subdivision`](../lean/LinkedParsimony/Subdivision.lean) | A nonnegative walk can use at most the alphabet size minus one steps. |
| `lem:padding` | [`constant_padding_zero`](../lean/LinkedParsimony/Subdivision.lean) | Padding at zero diagonal costs nothing. |
| `thm:finite` | [`finite_global_optimum`](../lean/LinkedParsimony/Minimum.lean) | Nested minimization over finite choices attains the global optimum. |
| `thm:joint` | [`linked_optimum`](../lean/LinkedParsimony/Joint.lean) | The coordinate transform and literal tree messages together optimize labelled histories. |
| `thm:uniform` | [`uniform_chain`](../lean/LinkedParsimony/Chains.lean) | A zero diagonal permits a fixed chain length on all edges including inactive arcs. |
| `lem:lcm` | [`common_multiple`](../lean/LinkedParsimony/Chains.lean) | The least common multiple supplies a positive period. |
| `lem:period` | [`remove_period`](../lean/LinkedParsimony/Chains.lean) | Disjoint block savings allow a simultaneous deletion size. |
| `thm:sharedlength` | [`shared_length`](../lean/LinkedParsimony/Chains.lean) | All sites share one bounded arc length without increasing any charge. |
| `thm:global` | [`global_chains`](../lean/LinkedParsimony/Chains.lean) | Finite history tables attain the joint optimum over unbounded subdivisions. |
| `thm:forced` | [`forced_length`](../lean/LinkedParsimony/Chains.lean) | Successor costs force divisibility by the full period. |
| `thm:stop` | [`length_cutoff`](../lean/LinkedParsimony/Chains.lean) | Domination by an earlier length gives a uniform stopping rule. |

## Representation

The zero-cost incoming arc to a tree root supplies an arbitrary dummy parent. A free tip carries an existentially chosen state. A fixed tip carries the observed state. In `realized` the latest site is at the head of the list and `HasTreeCost` records the literal labelling charge. The fixed-network statement covers negative rational matrices as well as nonnegative ones. Pruning uses nonnegative transition costs.

For subdivision, a finite history specifies endpoints, edge activity, matrices and a fee. All site lists on an edge have the same length. Only the final step is optional. The proof of `global_chains` uses bounded interior labels and allows each edge to have its own common length. Nonnegativity is required for the simultaneous deletion argument.

The DAG-to-tree translation, ordered topology enumeration, implementation running time and Python extension to ambiguous observations are outside these Lean statements. The [manuscript references](paper_routes.tsv) and [dependency checker](../checks/check_routes.py) link the proofs to the audited library.
