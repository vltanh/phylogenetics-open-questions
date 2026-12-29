# Formalization map

The [statement table](theorem-map.tsv) pairs labels in the [paper](paper.pdf) with [Challenge targets](../lean/palomar/FitchCompletion/Challenge.lean). The [route table](paper_routes.tsv) records the results cited inside their proofs. The [route checker](../checks/check_routes.py) compares these with dependencies derived from the Lean declarations. A label may group the construction, bounds and threshold variants of one mathematical argument.

## Model

* [Address trees](../lean/FitchCompletion/Defs.lean) have prefix-free natural-number paths. A mark must occur on the target path and outside the source path to witness an arc. The list cost counts inserted ordered arcs, and the vertex certificate ensures that the lists have the intended multiplicities. `RankedOn` expresses a topological ranking of the selected subset.
* [Layout instances](../lean/FitchCompletion/DeletionDefs.lean) have originals, an anchor and helpers indexed by all ordered pairs. The general threshold uses a loopless matrix and positive differences. The [undirected threshold](../lean/FitchCompletion/OrderDefs.lean) charges each edge once in label order.
* [Forest relations](../lean/FitchCompletion/ForestDefs.lean) give the terminal criterion for [deletion search](../lean/FitchCompletion/SearchDefs.lean). The Lean recursion specifies a choice of a violating pair. Correctness holds for either missing direction through the disjunction of the recursive results.

## Scope

The kernel proofs concern finite graph statements. The [paper](paper.pdf) gives trie suppression, the correspondence between acyclicity and topological ordering, the cited hardness assumptions, polynomial size and running time arguments, and the interpretation of the integer approximation inequalities. The [independent tests](../checks/test_deletion.py) compare search with literal tree optima and compare layout calculations with [Lean examples](../lean/scripts/RunLayout.lean).

The [editing development](../tournament-editing/docs/FORMALIZATION.md) has a separate proof map and Comparator.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:mark` | `deepest_mark_characterization` | [Claims](../lean/FitchCompletion/Claims.lean) | A deepest marked prefix decides each incoming arc. |
| `lem:mark` | `anchor_chain` | [Reduction](../lean/FitchCompletion/Reduction.lean) | The leaves missed by an anchor have increasing ranks on all induced arcs. |
| `lem:mark` | `missing_trans` | [Ranking](../lean/FitchCompletion/Ranking.lean) | Nonarcs form a transitive relation. |
| `lem:spine` | `spine_prescribed` | [Spine](../lean/FitchCompletion/Spine.lean) | Prefix-free addresses realize a ranked spine with marked private tips. |
| `lem:amplify` | `tournament_input` | [Claims](../lean/FitchCompletion/Claims.lean) | Amplification preserves tournaments. |
| `lem:amplify` | `vertex_certificate` | [Certificates](../lean/FitchCompletion/Certificates.lean) | The amplified vertex list is complete and duplicate-free. |
| `lem:forward` | `forward_realization` | [Reduction](../lean/FitchCompletion/Reduction.lean) | Any ranked subset gives a marked-tree completion with explicit cost bound. |
| `lem:forward` | `efficient_forward` | [LinearScale](../lean/FitchCompletion/LinearScale.lean) | The internal overhead is at most twice the product of source size and omitted size. |
| `lem:extract` | `completion_extract` | [Reduction](../lean/FitchCompletion/Reduction.lean) | A completion yields a ranked subset with an anchor lower bound. |
| `thm:add` | `reduction_iff` | [Reduction](../lean/FitchCompletion/Reduction.lean) | Exact threshold reduction for arbitrary sufficiently many anchors. |
| `thm:add` | `quadratic_reduction` | [Reduction](../lean/FitchCompletion/Reduction.lean) | A quadratic choice of anchor count suffices. |
| `cor:scale` | `approximation_transfer` | [Approximation](../lean/FitchCompletion/Approximation.lean) | Integer-scaled approximation bound. |
| `cor:scale` | `approximation_ratio` | [Approximation](../lean/FitchCompletion/Approximation.lean) | Relative error transfer with a quadratic scale. |
| `cor:scale` | `linear_transfer` | [LinearScale](../lean/FitchCompletion/LinearScale.lean) | Relative error transfer with a linear scale. |
| `lem:closure` | `largest_sub` | [OrderedDeletion](../lean/FitchCompletion/OrderedDeletion.lean) | Every Fitch subgraph is contained in the complement of nonarc reachability. |
| `lem:closure` | `closed_fitch` | [OrderedDeletion](../lean/FitchCompletion/OrderedDeletion.lean) | Comparable nonarc reachability gives a marked-tree realization. |
| `thm:oriented` | `oriented_comparable` | [OrderedDeletion](../lean/FitchCompletion/OrderedDeletion.lean) | Oriented inputs have comparable nonarc reachability. |
| `thm:oriented` | `ordered_deletion` | [OrderedDeletion](../lean/FitchCompletion/OrderedDeletion.lean) | Exact deletion threshold under this comparability condition. |
| `lem:forest` | `forest_iff` | [Forest](../lean/FitchCompletion/Forest.lean) | Nonarc preorders with linearly ordered successor classes characterize Fitch graphs. |
| `lem:branch` | `branch_rule` | [Search](../lean/FitchCompletion/Search.lean) | An incomparable successor pair permits either missing direction. |
| `lem:branch` | `terminal_rule` | [Search](../lean/FitchCompletion/Search.lean) | A forest preorder gives the exact terminal cost. |
| `lem:branch` | `search_progress` | [Search](../lean/FitchCompletion/Search.lean) | Forcing a fresh nonarc increases the deletion lower bound. |
| `thm:search` | `deletion_search` | [Search](../lean/FitchCompletion/Search.lean) | Closure and binary branching decide the deletion budget. |
| `lem:input` | `input_structure` | [Ranking](../lean/FitchCompletion/Ranking.lean) | The deletion instance is a loopless semicomplete digraph. |
| `lem:input` | `fit_sub` | [Ranking](../lean/FitchCompletion/Ranking.lean) | Every layout retains only input arcs. |
| `lem:input` | `fit_fitch` | [Spine](../lean/FitchCompletion/Spine.lean) | The graph of each layout has a marked-tree witness. |
| `lem:dominance` | `original_order` | [Ranking](../lean/FitchCompletion/Ranking.lean) | The retained original arcs respect a permutation. |
| `lem:dominance` | `fit_dominates` | [Ranking](../lean/FitchCompletion/Ranking.lean) | Every feasible output is contained in the graph of a layout. |
| `lem:sum` | `fit_identity` | [Arrangement](../lean/FitchCompletion/Arrangement.lean) | The layout cost is an additive constant plus directed positive differences. |
| `lem:sum` | `wire_cost` | [OrderedDeletion](../lean/FitchCompletion/OrderedDeletion.lean) | Positive differences give ordinary undirected edge lengths. |
| `thm:delete` | `deletion_iff` | [Arrangement](../lean/FitchCompletion/Arrangement.lean) | Exact thresholds for an arbitrary loopless demand matrix. |
| `thm:delete` | `linear_iff` | [OrderedDeletion](../lean/FitchCompletion/OrderedDeletion.lean) | Unit arc deletion is equivalent on these inputs to the minimum linear arrangement threshold. |
