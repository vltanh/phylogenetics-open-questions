# Paper–Lean correspondence

The pinned build verifies the finite graph and probability results below. The 17 exported targets passed the runtime axiom audit.

| Paper claim | Lean declarations | Model/interpretation |
|---|---|---|
| Lemma 1: actual network class and distinctness | `network_properties`, `network_ranks` | Literal nine-vertex directed graphs; level at most one follows from a single total reticulation. |
| Lemma 1: all graph histories and their minima | `paths_iff`, `walk_rank_bound`, `true_paths_complete`, `rival_paths_complete`, `internalMaps_complete`, `choices_iff`, `histories_iff`, `mdc_is_minimum`, `literal_cost_table`, `graph_scores_are_minima` | Enumerates internal maps and all directed paths; objective counts original-arc lineages. |
| Section 3: probability law and matching genealogies | `historyIndex_sound`, `historyIndex_eq_data`, `geneProbability_nonnegative`, `geneProbability_total`, `graph_probability_alignment` | Explicit finite Kingman history law; continuous-time interpretation is standard model background. |
| Theorem 2: exact risk comparison | `graph_cost_alignment`, `graph_risk_alignment`, `graph_expected_gap` | Original graph scores, not an assumed input cost table. |
| Theorem 2: uniform box and every inheritance probability | `first_component_lower`, `second_component_lower`, `uniform_gap`, `graph_uniform_gap` | Exact real-polynomial proof; valid on the physical parameter box. |
| Theorem 2: rational witness | `witness_gene_probability`, `witness_all_inheritance`, `graph_witness_gap` | Exact arithmetic at positive finite branch lengths. |
| Theorem 3: finite-sample rate | `witness_difference_law`, `witness_tilted_moment`, `sampleMass_total`, `sample_tilted_total`, `witness_recovery_bound`, `graph_recovery_bound` | Full finite iid product law, including ties. |
| Theorem 3: arbitrary exact optimizer and count penalty | `exact_selector_bound`, `size_penalty_cancels` | A selected global minimum must beat each rival; no claim that the displayed rival is itself globally optimal. |
| Statistical inconsistency | `graph_recovery_tends_to_zero` | Geometric upper bound and nonnegative recovery probability. |

The 17 Palomar target statements are generated with exact source headers. Definitions are copied independently into Challenge and Solution namespaces. Supporting lemmas remain in the proof library.
