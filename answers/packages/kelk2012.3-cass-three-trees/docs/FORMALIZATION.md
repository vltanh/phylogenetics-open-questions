# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/CassThreeTrees/formalization.yaml) share the labels below. [Challenge](../lean/palomar/CassThreeTrees/Challenge.lean) contains the shared definitions and imports only Mathlib. [Solution](../lean/palomar/CassThreeTrees/Solution.lean) imports the proof library. The [target map](../checks/target-map.json) selects the statements for [Comparator](../lean/palomar/CassThreeTrees/comparator.json).

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Input (`prop:input`) | [Verified](../lean/CassThreeTrees/Verified.lean) | `three_binary_inputs` |
| Input (`prop:input`) | [Laminar](../lean/CassThreeTrees/Laminar.lean) | `proper_inputs` |
| Input (`prop:input`) | [Witnesses](../lean/CassThreeTrees/Witnesses.lean) | `published_comparison` |
| Input (`prop:input`) | [Gap](../lean/CassThreeTrees/Gap.lean) | `input_trees` |
| One component (`lem:connected`) | [Verified](../lean/CassThreeTrees/Verified.lean) | `separating_input`, `connected_input`, `incompatibility_paths` |
| One component (`lem:connected`) | [Laminar](../lean/CassThreeTrees/Laminar.lean) | `single_tangled_component` |
| Deletion obstruction (`lem:triple`) | [Verified](../lean/CassThreeTrees/Verified.lean) | `leaf_deletion_triple` |
| Reduction to a block (`lem:block`) | [Blocks](../lean/CassThreeTrees/Blocks.lean) | `representing_block` |
| Indegree excess (`lem:excess`) | [Level](../lean/CassThreeTrees/Level.lean) | `at_least_three` |
| Minimum level (`thm:level`) | [Level](../lean/CassThreeTrees/Level.lean) | `level_lower_bound` |
| Minimum level (`thm:level`) | [Verified](../lean/CassThreeTrees/Verified.lean) | `representing_level_three_witness` |
| Minimum level (`thm:level`) | [Witnesses](../lean/CassThreeTrees/Witnesses.lean) | `figure_certificate`, `optimal_level_is_three` |
| Hierarchy check (`lem:shape`) | [Hierarchies](../lean/CassThreeTrees/Hierarchies.lean) | `exact_hierarchies` |
| Testing an attachment (`lem:row`) | [PairCheck](../lean/CassThreeTrees/PairCheck.lean) | `row_consistency`, `pair_mask`, `allowed_rows` |
| Enumeration (`lem:recursion`) | [Correspondence](../lean/CassThreeTrees/Correspondence.lean) | `slots_of_raw`, `raw_iff_run`, `search_iff` |
| Exhaustion (`lem:negative`) | [Cases](../lean/CassThreeTrees/Cases.lean) | `flexible_exhaustion`, `cass_has_no_raw_candidate_through_three` |
| Budget four (`lem:trace`) | [Trace](../lean/CassThreeTrees/Trace.lean) | `cass_can_return_level_four` |
| Budget four (`lem:trace`) | [Verified](../lean/CassThreeTrees/Verified.lean) | `representing_level_four_witness` |
| Budget four (`lem:trace`) | [Witnesses](../lean/CassThreeTrees/Witnesses.lean) | `output_certificate` |
| First successful budget (`thm:gap`) | [Witnesses](../lean/CassThreeTrees/Witnesses.lean) | `first_success_at_four` |
| First successful budget (`thm:gap`) | [Correspondence](../lean/CassThreeTrees/Correspondence.lean) | `minimum_budget` |
| A single omitted collapse (`prop:relax`) | [Correspondence](../lean/CassThreeTrees/Correspondence.lean) | `one_skip` |
| Answer to the three-tree question (`thm:answer`) | [Gap](../lean/CassThreeTrees/Gap.lean) | `three_tree_gap` |

## Reading the model

Each taxon is encoded by one bit. [Defs](../lean/CassThreeTrees/Defs.lean) lists the forks and their nontrivial cluster masks. The proof checks the cluster multisets and the distinctness of the families up to permutation.

The graph representation permits any finite vertex set in a topological numbering. Parent choices decrease strictly until the root. Labels may share a vertex in an induced subproblem. The predicate `Block` forbids a side disconnected by a vertex cut. A representing set is connected by its switching. The inequality in `LevelAtMost` bounds the cycle rank of each block. [GraphCheck](../lean/CassThreeTrees/GraphCheck.lean) derives the bound from total excess and certifies paths and cut tests for the displayed witnesses.

The state records blocks, masks and the requirement to take a dummy next if a collapse is deferred. The profile uses switching rows to follow attachment positions. The diagram keeps the edges in the same order. The inductive relation `CassRun` uses the direct row test. The numerical search uses the union of per-position masks. The search over `flexible` allows a fresh policy at each inward choice. The successful sequence uses ordinary choices for every fixed policy. The separate `skipWitness` permits one nonstandard step.

Lean uses finite topologically numbered graphs for the optimum and diagrams with edge-indexed switching rows for the CASS recursion. It proves the mask test equivalent to coverage in the updated rows. The paper interprets row paths on the switched graph, transfers the graph model by topological numbering and applies the published decomposition. The independent graph enumeration and PhyloCass replay are executable checks.
