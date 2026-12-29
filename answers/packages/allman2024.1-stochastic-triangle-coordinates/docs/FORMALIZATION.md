# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/TriangleCoordinates/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/TriangleCoordinates/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/TriangleCoordinates/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Chart identities (`lem:algebra`) | [Algebra](../lean/TriangleCoordinates/Algebra.lean) | `delta_observe`, `radius_eq`, `U_observe`, `V_observe`, `W_observe`, `P_observe`, `H₁_observe`, `H₂_observe`, `W_split`, `c_identity`, `d_identity`, `a_identity`, `b_identity`, `e_identity` |
| Signs and denominators (`lem:positive`) | [Domain](../lean/TriangleCoordinates/Domain.lean) | `positive_of_stochastic`, `regular_of_basic`, `allowed_of_feasible`, `observe_regular`, `observe_basic`, `radius_positive`, `radius_pos`, `observe_allowed`, `observe_feasible`, `recover_positive`, `recover_stochastic` |
| Inverse identities (`lem:round`) | [Inverse](../lean/TriangleCoordinates/Inverse.lean) | `observe_a`, `observe_b`, `observe_e`, `recover_complement`, `recover_weight₁`, `recover_weight₂`, `recover_crossWeight`, `observe_recover_allowed`, `recover_observe_positive`, `radius_recover_allowed`, `observe_recover`, `recover_observe`, `radius_recover` |
| Local image and fibres (`thm:image`) | [Main](../lean/TriangleCoordinates/Main.lean) | `stochastic_image`, `fibre_characterization`, `recover_injective`, `objective_values` |
| Bounded polynomial tests (`lem:tests`) | [Domain](../lean/TriangleCoordinates/Domain.lean) | `feasible_interval`, `feasible_signs` |
| Bounded polynomial tests (`lem:tests`) | [PolynomialTests](../lean/TriangleCoordinates/PolynomialTests.lean) | `degree_bounds`, `roots_bound`, `root_count`, `root_mem`, `root_tests` |
| Finite membership test (`thm:sampling`) | [Sampling](../lean/TriangleCoordinates/Sampling.lean) | `neighbouring_cuts`, `signs_in_cell`, `finite_witness`, `finite_image` |
| An isolated point and a separate interval (`prop:example`) | [Main](../lean/TriangleCoordinates/Main.lean) | `noninterval_example` |
| An isolated point and a separate interval (`prop:example`) | [Example](../lean/TriangleCoordinates/Example.lean) | `example_range` |
| Normalized cycle (`lem:normalize`) | [Normalization](../lean/TriangleCoordinates/Normalization.lean) | `gain_bounds`, `normalized_positive`, `anchor_entries`, `normalized_obs`, `normalized_unique`, `scale_identity`, `shift_admissible`, `lift_admissible` |
| A sharp shared-edge constraint (`prop:capacity`) | [Capacity](../lean/TriangleCoordinates/Capacity.lean) | `gain_formulas`, `port_bound`, `shared_example` |
| Network chart and all lifts (`thm:global`) | [Network](../lean/TriangleCoordinates/Network.lean) | `capacity_pos`, `project_candidate`, `project_accepts`, `decode_project`, `decode_valid`, `project_decode`, `shifts_decode`, `network_image`, `network_fibre`, `network_dimension` |
| Descent through the chart (`lem:descent`) | [Descent](../lean/TriangleCoordinates/Descent.lean) | `join_onto`, `join_div`, `represent`, `replace_finite`, `network_descent`, `reduced_value`, `network_values` |
| Full CF search and optimality (`thm:network`) | [Incidence](../lean/TriangleCoordinates/Incidence.lean) | `ports_injective`, `edge_scaling`, `shared_factor`, `other_edges`, `factors_of_site`, `network_search`, `network_optimum` |
| Eliminating one subtree (`lem:message`) | [Messages](../lean/TriangleCoordinates/Messages.lean) | `message_exact`, `passes_local`, `passes_link` |
| Forest membership (`thm:forest`) | [Messages](../lean/TriangleCoordinates/Messages.lean) | `root_inside`, `endpoint_inside`, `fits_congr`, `combine` |
| Forest membership (`thm:forest`) | [Forest](../lean/TriangleCoordinates/Forest.lean) | `fits_join`, `fits_link`, `forest_extension`, `forest_fits`, `forest_search` |

## Local coordinates

[Defs](../lean/TriangleCoordinates/Defs.lean) gives the coordinate order, stochastic and positive-scale domains, sign conditions and rational recovery. [RootDefs](../lean/TriangleCoordinates/RootDefs.lean) defines the polynomial cuts and samples. The finite test uses exact real roots. The executable program isolates those roots with SymPy.

## Network coordinates

[NetworkDefs](../lean/TriangleCoordinates/NetworkDefs.lean) assigns cycle parameters and full edge probabilities to a `Config`. The projection to `Search` uses a ratio triple at each cycle and one positive weight at each distinct incident cut. The radius vector is existential in `network_image`. The theorem `network_fibre` gives a unique radius vector for each lift.

[IncidenceDefs](../lean/TriangleCoordinates/IncidenceDefs.lean) states the incidence constraints and single-cycle factorization. The hypothesis `singleSite` compares the conditional probabilities of Proposition 12 using the full incident edge probabilities. `factors_of_site` proves invariance under auxiliary row replacements. `network_search` then preserves the entire CF vector by taking the objective to be the identity.

[PlanDefs](../lean/TriangleCoordinates/PlanDefs.lean) groups independent components and attaches disjoint child subtrees. `covers` requires all vertices and all shared edges. The root sets in `passes` use suprema with zero adjoined. `forest_extension` and `forest_search` prove exactness of these tests.

The formal model starts from Proposition 36(a) and assumes Proposition 12 for the full CF map. The manuscript interprets these formulas under the network multispecies coalescent and explains why shared cuts form a forest. Lean takes a covering plan as input. Graph decomposition, root isolation software and performance of any optimizer lie outside the kernel proof.
