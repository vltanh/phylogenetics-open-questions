# Scope of the Lean proofs

| Mathematical step | Lean coverage |
| --- | --- |
| Coarse upper bound | `smaller_le_half` and `total_smaller_le` bound the total of a list of cuts by the deletion budget times half the vertex budget. |
| Genuine disconnections | `halving_trace_product` and `halving_trace_log_bound` bound the number of charges on a shrinking vertex component. `sum_bridge_charges` aggregates vertex and split counts. |
| Cycle rank | `nonbridge_rank_drop`, `bridge_rank_invariant` and `isolated_vertex_rank_invariant` check the count changes. `replacement_charges_le_rank` bounds successful replacements in a rank trace. |
| Combined upper bound | `rank_sensitive_bound` combines the genuine split budget and the successful replacement budget. |
| Sharp lower examples | `total_selected_lower` gives the aggregate when every selected cut has large sides. The source constructions and the legal forest-path schedule supply its hypotheses in the manuscript. The checker tests compatibility, preprocessing, forest replacements and the charges on graph instances. |

Lean models the cut sizes and the numerical transitions. The correspondence with the BuildNT and PPSS input and deletion rules is established in the manuscript. The score measures sizes of pre-replacement forest trees.
