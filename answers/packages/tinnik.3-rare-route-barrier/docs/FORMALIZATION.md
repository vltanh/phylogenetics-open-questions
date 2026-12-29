# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/RareRoute/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/RareRoute/Challenge.lean) imports definitions and the [Solution](../lean/palomar/RareRoute/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `arc_rank_increases` |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `vertex_count` |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `arc_count` |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `leaf_count` |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `cyclomatic_count` |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `core_connected` |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `bridge_iff_pendant` |
| `thm:graph` | [Graph](../lean/RareRoute/Graph.lean) | `arc_clock_decreases` |
| `thm:routes` | [Trace](../lean/RareRoute/Trace.lean) | `terminalExit_eq_zero_iff` |
| `thm:routes` | [Contraction](../lean/RareRoute/Contraction.lean) | `full_contraction_is_emittedRaw` |
| `thm:routes` | [Contraction](../lean/RareRoute/Contraction.lean) | `nonrare_literal_contractions_agree` |
| `thm:routes` | [Contraction](../lean/RareRoute/Contraction.lean) | `rare_literal_contractions_distinct` |
| `thm:routes` | [Routing](../lean/RareRoute/Routing.lean) | `sourceMass_continue` |
| `thm:routes` | [Routing](../lean/RareRoute/Routing.lean) | `sourceMass_exit` |
| `thm:routes` | [Routing](../lean/RareRoute/Routing.lean) | `sourceMass_total` |
| `thm:routes` | [BitLaw](../lean/RareRoute/BitLaw.lean) | `literal_exit_expectation` |
| `thm:routes` | [BitLaw](../lean/RareRoute/BitLaw.lean) | `uniform_bit_pushforward` |
| `thm:barrier` | [Testing](../lean/RareRoute/Testing.lean) | `ladder_testing_bound` |
| `thm:barrier` | [Testing](../lean/RareRoute/Testing.lean) | `displayed_exact_risk` |
| `thm:barrier` | [Testing](../lean/RareRoute/Testing.lean) | `loci_lower_bound` |
| `thm:cf` | [Distances](../lean/RareRoute/Distances.lean) | `fourSums_rareA` |
| `thm:cf` | [Distances](../lean/RareRoute/Distances.lean) | `fourSums_rareB` |
| `thm:cf` | [Distances](../lean/RareRoute/Distances.lean) | `fourSums_C` |
| `thm:cf` | [Distances](../lean/RareRoute/Distances.lean) | `fourSums_side` |
| `thm:cf` | [Quartet](../lean/RareRoute/Quartet.lean) | `metricCF_route` |
| `thm:cf` | [Quartet](../lean/RareRoute/Quartet.lean) | `routed_left` |
| `thm:cf` | [Quartet](../lean/RareRoute/Quartet.lean) | `routed_right` |
| `thm:cf` | [Distances](../lean/RareRoute/Distances.lean) | `fourSums_literal` |
| `thm:cf` | [Quartet](../lean/RareRoute/Quartet.lean) | `p_coordinate_lower` |
| `thm:cf` | [Quartet](../lean/RareRoute/Quartet.lean) | `q_coordinate_lower` |
| `thm:cf` | [Quartet](../lean/RareRoute/Quartet.lean) | `laws_distinct` |
| `thm:quartet` | [Quartet](../lean/RareRoute/Quartet.lean) | `rho_bounds` |
| `thm:quartet` | [Quartet](../lean/RareRoute/Quartet.lean) | `sample_bounds` |
| `thm:quartet` | [Quartet](../lean/RareRoute/Quartet.lean) | `sample_bounds_explicit` |
| `thm:quartet` | [Quartet](../lean/RareRoute/Quartet.lean) | `quartet_loci_lower` |
| `thm:quartet` | [Quartet](../lean/RareRoute/Quartet.lean) | `sufficient_loci` |
| `thm:quartet` | [Quartet](../lean/RareRoute/Quartet.lean) | `ladder_sufficient_loci` |
| `thm:pair` | [Inference](../lean/RareRoute/Inference.lean) | `affinity_identity` |
| `thm:pair` | [Inference](../lean/RareRoute/Inference.lean) | `iid_pair_bounds` |
| `thm:pair` | [Inference](../lean/RareRoute/Inference.lean) | `pair_lower` |
| `thm:empirical` | [Moments](../lean/RareRoute/Moments.lean) | `centered_second_moment` |
| `thm:empirical` | [Moments](../lean/RareRoute/Moments.lean) | `frequency_variance` |
| `thm:empirical` | [Moments](../lean/RareRoute/Moments.lean) | `empirical_risk` |
| `thm:classes` | [Inference](../lean/RareRoute/Inference.lean) | `class_necessity` |
| `thm:classes` | [Inference](../lean/RareRoute/Inference.lean) | `hellinger_triangle_sq` |
| `thm:classes` | [Inference](../lean/RareRoute/Inference.lean) | `class_sufficiency` |
| `thm:classes` | [Inference](../lean/RareRoute/Inference.lean) | `class_criterion` |
| `thm:dated` | [Cherry](../lean/RareRoute/Cherry.lean) | `dated_risk` |
| `lem:triple` | [Survival](../lean/RareRoute/Survival.lean) | `triple_survival` |
| `lem:triple` | [Survival](../lean/RareRoute/Survival.lean) | `triple_half` |
| `lem:triple` | [Cherry](../lean/RareRoute/Cherry.lean) | `cherry_background` |
| `thm:report` | [Cherry](../lean/RareRoute/Cherry.lean) | `cherry_affinity` |
| `thm:report` | [Reporting](../lean/RareRoute/Reporting.lean) | `noisy_separation` |
| `thm:report` | [Reporting](../lean/RareRoute/Reporting.lean) | `noisy_risk` |

Lean proves the finite graph and routing results, displayed risk, dated report risk, survival integral, cherry and noise bounds, quartet laws and risk, histogram moments and the separation criterion. The manuscript connects the coalescent to these finite experiments, proves the topology interpretation of the cherry reports and explains the conditional sequence channel. Independent checks enumerate small switching graphs, Kingman mergers and optimal count decisions.
