# Formalization map

The [statement table](theorem-map.tsv) pairs labelled [paper](paper.pdf) statements with named [Challenge targets](../lean/palomar/SprtaAugmentation/Challenge.lean). The [route table](paper_routes.tsv) records references in their proofs. The [route checker](../checks/check_routes.py) compares them to declarations reached by the Lean proofs.

## Network model

[Tree](../lean/SprtaAugmentation/DisplayDefs.lean) carries ordered head and tail lists at each incoming branch. The root has a stem. Head and tail lists are indexed by move identity. A selection is a Boolean predicate on indices.

* The [gate list](../lean/SprtaAugmentation/NetworkDefs.lean) gives every nonstem vertex a support parent and possibly an extra parent. Distinct keys and a permutation between the endpoint lists define `Tree.indexed`. These conditions are decidable properties of the wiring, independent of acyclicity. The arity certificate gives exact multisets of vertices, support parents, extra parents and reticulation vertices.
* [Switching](../lean/SprtaAugmentation/DisplayDefs.lean) is a recursive reading of splits and merges, with an empty value for dead branches. The lower stage returns a leftmost lead, proposal feeds and the upper continuation. `Tree.display` reads this circuit. `Tree.spr` independently extracts clades, cuts their inputs and inserts them at tails before pruning. The statements cover individual legal moves, the empty choice and disjoint batches with surviving destinations. They compare ordered topologies, which implies agreement after forgetting the order.
* [Independent blocks](../lean/SprtaAugmentation/BlocksDefs.lean) give a family indexed by Boolean choices on rooted triples. Equality of readouts recovers the chosen bits.
* [Fixed ports](../lean/SprtaAugmentation/Defs.lean) use reflexive reachability and exclude all nonempty closed walks. [Retention tables](../lean/SprtaAugmentation/RetainDefs.lean) satisfy the sink recurrence. The strong-component specification uses mutual reachability. Optimality holds for any qualifying table and local maximizers.

The gate list and compositional circuit are formalized separately. The paper explains their correspondence, suppression of markers, the binary scaffold for fixed ports and the time analysis. The proof of hardness invokes classical feedback arc set complexity. Neither likelihood computation nor Python implementation correctness is a Lean target. The [fixture](../lean/scripts/RunSummary.lean) exercises the graph, switching and direct regraft definitions against the [Python tests](../checks/test_summary.py).

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `thm:network` | `network_acyclic` | [Network](../lean/SprtaAugmentation/Network.lean) | The planted network has no directed cycle. |
| `thm:network` | `network_arities` | [Arity](../lean/SprtaAugmentation/Arity.lean) | Branch, merge and terminal incidences. |
| `thm:network` | `network_size` | [Arity](../lean/SprtaAugmentation/Arity.lean) | Gate and reticulation counts for the marked network. |
| `lem:route` | `merge_chain` | [Display](../lean/SprtaAugmentation/Display.lean) | One selected incoming arc diverts the entire continuing subtree. |
| `lem:route` | `routing_rule` | [Display](../lean/SprtaAugmentation/Display.lean) | The lower and upper circuits implement disjoint captures. |
| `thm:display` | `compatible_display` | [Display](../lean/SprtaAugmentation/Display.lean) | A compatible batch displays the pruned and regrafted topology. |
| `thm:display` | `backbone_display` | [Display](../lean/SprtaAugmentation/Display.lean) | The support choice displays the backbone. |
| `thm:display` | `single_display` | [Display](../lean/SprtaAugmentation/Display.lean) | Every legal individual placement can be displayed. |
| `cor:blocks` | `independent_moves` | [Blocks](../lean/SprtaAugmentation/Blocks.lean) | Independent choices on triples have distinct topologies. |
| `thm:interaction` | `interaction_criterion` | [Main](../lean/SprtaAugmentation/Main.lean) | Acyclicity is equivalent to acyclicity on the proposals. |
| `thm:ports` | `port_reduction` | [Main](../lean/SprtaAugmentation/Main.lean) | Fixed ports realize the cycles of a directed graph. |
| `cor:threshold` | `weighted_threshold_reduction` | [Main](../lean/SprtaAugmentation/Main.lean) | The same subset witnesses each weight threshold. |
| `thm:pendant` | `free_pendant_ports_acyclic` | [Main](../lean/SprtaAugmentation/Main.lean) | Outgoing ports above incoming ports on pendant chains allow every arc. |
| `lem:sink` | `sink_rule` | [Retain](../lean/SprtaAugmentation/Retain.lean) | A nonempty acyclic subset has a removable sink. |
| `lem:sink` | `table_exact` | [Retain](../lean/SprtaAugmentation/Retain.lean) | The sink recurrence recognizes exactly the acyclic masks. |
| `lem:sink` | `mass_step` | [Retain](../lean/SprtaAugmentation/Retain.lean) | The weight update by one bit is exact. |
| `thm:optimum` | `best_exists` | [Retain](../lean/SprtaAugmentation/Retain.lean) | The empty mask guarantees existence of a component optimum. |
| `thm:optimum` | `component_cycles` | [Retain](../lean/SprtaAugmentation/Retain.lean) | A closed walk lies in a single strong component. |
| `thm:optimum` | `optimum_union` | [Retain](../lean/SprtaAugmentation/Retain.lean) | Optimal local masks give a global optimum. |
| `thm:optimum` | `optimal_retention` | [Retain](../lean/SprtaAugmentation/Retain.lean) | The optimizer retains maximum weight on an acyclic augmentation. |
