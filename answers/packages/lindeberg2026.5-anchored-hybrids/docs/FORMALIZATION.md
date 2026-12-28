# Proof map

The [paper](paper.pdf) uses the definitions in [Lindeberg et al.](https://arxiv.org/abs/2511.07965) for the relation and optional incomparability data. The [Lean library](../lean/AnchoredHybrids) puts the definitions in `AnchoredHybridsDraft` and proofs in `AnchoredHybridsDraft.Proof`. The [Challenge](../lean/palomar/AnchoredHybrids/Challenge.lean) and [Solution](../lean/palomar/AnchoredHybrids/Solution.lean) use unqualified theorem names within `AnchoredHybridsDraft`. The [metadata](../lean/palomar/AnchoredHybrids/formalization.yaml) maps those names to TeX labels.

## Definitions

[Model](../lean/AnchoredHybrids/Model.lean) uses a finite arc set without directed cycles. `Descends g a b` means that a reaches b, including equality. A network has a vertex reaching every vertex. Hybrid status is determined by the number of distinct incoming arcs of the original DAG, even for leaves and vertices in several blocks. `Level` takes a maximum over induced vertex sets satisfying the connectedness and deletion tests. Its value agrees with the maximum over maximal blocks by extension and monotonicity of the count.

[InputDefs](../lean/AnchoredHybrids/InputDefs.lean) represents unordered pairs with repetition by `Sym2`. `IsLCA` uses a common ancestor below all common ancestors. For finite DAGs this is equivalent to having a unique minimal one. `Realizes` requires exactly the indicated sinks and reads equality or strict ancestry using positive reverse reachability in the raw relation. `Paired` further checks incomparability. Unmentioned pairs need no LCA. The Boolean parameters of `Budget` select a network requirement and the per-block objective respectively. The source has a nonempty label set. The Lean implications also allow empty types wherever their statements omit nonemptiness. On source instances the embedding of leaves forces a nonempty vertex set.

[RawDefs](../lean/AnchoredHybrids/RawDefs.lean) gives the comparisons `Listed` for a complete table, the deletion predicate `Peer` and the equivalent objective `pairLevel`. The partial table `Demands` uses separate positive and negative membership data and always fixes the private anchor memberships. [SizeDefs](../lean/AnchoredHybrids/SizeDefs.lean) specifies simultaneous cost domination and the functions used in the certificate bound.

## Numbered results

| Paper label | Formal statements and proof |
| --- | --- |
| `lem:forcing` | `listed_acyclic` in `ListedOrder` ranks labels. `listed_iff` in `Listed` extracts an embedding of the rows from raw comparisons and proves the converse. `anchored_constraints_force_signatures` in `Force` reads row and leaf signatures, using the least property of each outsider LCA. |
| `thm:global` | `mixed_signature_has_hybrid` and `anchored_global_lower` in `Lower` use a highest vertex of the given signature. `Sites`, `Diagram`, `Realize` and `Gates` build the cover graph and prove `ancestor_forest_optimum`. The internal order on sites places ancestors first so cover edges point toward descendants. |
| `lem:block` | `common_block` in `Block` applies the boundary argument of `Walk`. A walk leaving the set of common peers must return at the same vertex. The induced walk survives each permitted deletion. |
| `lem:verify` | `level_by_pairs` in `Peer` compares the maximum over biconnected sets to the maximum over distinct peers. The deletion predicate `Together` allows any set of survivors omitting at most one vertex. |
| `thm:block` | `Overlap` proves the peer tests for rows and highest vertices. `local_block_lower` in `Floor` works with pairwise common ancestors. `dag_block_lower` obtains them from anchor exclusions and `antichain_block_lower` uses a root. `antichain_simultaneous_optimum` in `Groups` bounds each block by its component in the graph of overlapping rows. |
| `lem:raw` | `partial_acyclic` ranks the comparisons in `Demands` even if the data contradict each other. |
| `thm:completion` | `completion_lower` reads actual memberships without assigning LCAs to unspecified tests. `completion_upper` specializes the simultaneous construction. `completion_iff` gives the joint budget test for either graph class. See `Read`, `Completion` and `Realization`. |
| `thm:conflict` | `conflict_criterion` in `Conflict` colors active leaves by the distinct mixed signatures in their completed component or globally. Conversely, unions within each required component and color give a completion for the local bound. For the global bound each color uses one union. `ConflictDefs` defines `ConflictBound`, including the disjointness requirement for inactive leaves. The incompatible optima example is calculated in the paper and in [the exhaustive check](../checks/conflicts_test.py). |
| `lem:color` | `color_cost` and `color_completion` in `Colors` identify both table costs with the number of distinct signatures and relate their bound to a proper coloring. |
| `thm:hard` | `color_witness` in `Reduction` gives an explicit network existence theorem at the number of colors used. `coloring_reduction` proves the equivalence for every budget. The input edge relation may be arbitrary. The tuple flag selects either an empty second relation or the comparison between the shared row pairs. |
| `thm:small` | `small_core` in `Size` bounds a reachability projection retaining arbitrary marks. `small_model` and `budget_certificate` in `Certificate` transfer the labels, paired realization, network condition and both costs to a bounded graph numbered by `Fin`. |

## Certificate proof

`Thin` projects a DAG to the Hasse diagram on retained vertices. For comparisons between projections, inactive vertices remain isolated on the ambient type. They contribute no hybrids. `Cost` bounds a set of pairwise peer hybrids by level. `Barrier` gives a sufficient condition under which projection preserves the peer relation between surviving hybrids and introduces no new hybrid. `Frame` selects an inclusion-minimal admissible diagram between marks.

`Shadows` and `Median` prove the alternative between a majority triple and separation from all marks by deleting at most two vertices. `Region` orients the separating vertices and `Shorten` uses the sufficient condition to contradict minimality. `Private` associates each unmarked nonhybrid to an ordered pair with a unique two-edge path. `Size` counts the resulting vertices. `Enumerate` restricts to active vertices and `Records` proves preservation of leaves, all defined LCAs and the optional root. No preservation of undefined LCAs is needed for the input semantics.

## Scope

The [proof dependencies](paper_routes.tsv) agree with those obtained from Lean by the [audit](../lean/scripts/Audit.lean). The complexity classification additionally uses the manuscript's explicit encoding, polynomial-time construction and verifier analysis, the external graph 3-colorability theorem and an NP-oracle search argument. The Python implementation and those complexity-theoretic arguments are outside the formal claims. See the [verification guide](../VERIFICATION.md) for replay commands.
