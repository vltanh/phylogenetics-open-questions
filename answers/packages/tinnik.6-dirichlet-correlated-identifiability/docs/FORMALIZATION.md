# Formalization map

[Paper labels](theorem-map.tsv) identify the results verified by Comparator in the namespace `CorrelatedToBChallenge`. [Proof references](paper_routes.tsv) are compared to the dependency graph exported by Lean. All proof modules use the `CorrelatedToB` namespace.

## Models

[NetworkDefs](../lean/CorrelatedToB/NetworkDefs.lean) specifies the sufficient criteria for generic detection. [UrnDefs](../lean/CorrelatedToB/UrnDefs.lean) defines a distribution on whole rooted gene trees by the finite history sum with an allocation parameter per vertex. [IntegralDefs](../lean/CorrelatedToB/IntegralDefs.lean) integrates that law over compact latent draws. In particular, taking the compact cube and its projections covers arbitrary Borel laws of the correlation vector. The latent draw and the gene tree are sampled afresh at each locus.

[SampleDefs](../lean/CorrelatedToB/SampleDefs.lean) gives a finite mixture of displayed trees and vector coalescents, the coverage rule and the event of recovery by the mathematical TINNiK algorithm. The tree of blobs is represented by its nonempty proper cut sides. An exact builder for tree metrics and a likelihood maximizer are universally quantified. The cut statistic uses a strict Gaussian upper tail on the closed simplex. The deterministic outcome at a pure quartet is proved in [Boundary](../lean/CorrelatedToB/Boundary.lean).

[GapDefs](../lean/CorrelatedToB/GapDefs.lean) expresses ordered separation at a common normalized assignment. The quantitative result selects a witness separately for each given unresolved induced quartet. [Defs](../lean/CorrelatedToB/Defs.lean) describes the finite first merger programs and algebraic separation certificates. The interpreter traversing an input graph and its complexity lie outside the formal claims.

## Correspondence

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `lem:routing` | `draw_stochastic` | [Routing](../lean/CorrelatedToB/Routing.lean) | Draws stay nonnegative and sum to one after any history. |
| `lem:routing` | `route_permutation` | [Routing](../lean/CorrelatedToB/Routing.lean) | Permuting assignments leaves their joint weight unchanged. |
| `lem:routing` | `routing_completion_mass` | [Routing](../lean/CorrelatedToB/Routing.lean) | The total conditional mass of all continuations is one. |
| `lem:routing` | `routing_vertices` | [Routing](../lean/CorrelatedToB/Routing.lean) | Deterministic inheritance gives the corresponding pure word. |
| `lem:routing` | `single_lineage` | [Routing](../lean/CorrelatedToB/Routing.lean) | The probability for one lineage is independent of correlation. |
| `lem:routing` | `independent_draw` | [Routing](../lean/CorrelatedToB/Routing.lean) | Zero correlation gives the base probabilities at every draw. |
| `lem:routing` | `common_pure_draw` | [Routing](../lean/CorrelatedToB/Routing.lean) | Unit correlation preserves a nonempty pure history. |
| `lem:program` | `program_polynomial` | [Programs](../lean/CorrelatedToB/Programs.lean) | Evaluating the constructed polynomial computes the program value. |
| `lem:program` | `program_unitInterval` | [Programs](../lean/CorrelatedToB/Programs.lean) | Valid programs map stochastic parameters to the unit interval. |
| `lem:program` | `first_merger_mass` | [Programs](../lean/CorrelatedToB/Programs.lean) | The first merger and survival alternatives sum to one. |
| `lem:program` | `one_lineage_program` | [Programs](../lean/CorrelatedToB/Programs.lean) | A fresh single draw gives an affine interpolation. |
| `lem:program` | `complementary_mergers` | [Programs](../lean/CorrelatedToB/Programs.lean) | Disjoint pairs give the same quartet. |
| `lem:mix` | `unique_bad_mixing` | [Certificates](../lean/CorrelatedToB/Certificates.lean) | At most one interior weight yields a repeated entry. |
| `lem:mix` | `two_choice_gap` | [Certificates](../lean/CorrelatedToB/Certificates.lean) | A fixed choice of weights gives a uniform gap for signed excesses. |
| `lem:mix` | `long_cut_excess` | [Certificates](../lean/CorrelatedToB/Certificates.lean) | A matching probability of at least three quarters gives excess at least five eighths. |
| `lem:mix` | `bounded_gap` | [Certificates](../lean/CorrelatedToB/Certificates.lean) | Weight one third gives a gap of at least one twelfth in the stated excess range. |
| `thm:certificates` | `finite_noncut_certificate` | [Certificates](../lean/CorrelatedToB/Certificates.lean) | An evaluation at each candidate weight certifies the separation polynomial. |
| `thm:certificates` | `uniform_noncut_certificate` | [Certificates](../lean/CorrelatedToB/Certificates.lean) | A single evaluation with bounded excesses certifies the separation polynomial. |
| `lem:scalar` | `coalescent_family` | [Detection](../lean/CorrelatedToB/Detection.lean) | A scalar correlation gives analytic factors with symmetry and strict corner comparison. |
| `lem:scalar` | `mixture_family` | [Detection](../lean/CorrelatedToB/Detection.lean) | The sufficient properties are closed under finite convex combinations. |
| `lem:display` | `switch_quartet` | [Displayed](../lean/CorrelatedToB/Displayed.lean) | Every binary parent choice displays exactly one quartet on each set of four. |
| `lem:display` | `displayed_split` | [Displayed](../lean/CorrelatedToB/Displayed.lean) | Deleted arcs of zero mass preserve any forced displayed split. |
| `lem:display` | `displayed_family` | [Displayed](../lean/CorrelatedToB/Displayed.lean) | The displayed tree factors satisfy the sufficient properties. |
| `lem:witness` | `comparison_witness` | [Detection](../lean/CorrelatedToB/Detection.lean) | Each required comparison has a deterministic witness at the prescribed positive lengths. |
| `thm:detection` | `generic_detection` | [Detection](../lean/CorrelatedToB/Detection.lean) | The failure of detectability is null jointly. |
| `thm:detection` | `fixed_detection` | [Fixed](../lean/CorrelatedToB/Fixed.lean) | Each positive length vector has a null exceptional set of inheritance coordinates. |
| `thm:reconstruction` | `reconstruct_detectable` | [Detection](../lean/CorrelatedToB/Detection.lean) | Detectable population factors recover the reduced unrooted tree of blobs. |
| `thm:reconstruction` | `recover_family` | [Detection](../lean/CorrelatedToB/Detection.lean) | Population reconstruction succeeds outside a generic null set. |
| `thm:reconstruction` | `fixed_recovery` | [Fixed](../lean/CorrelatedToB/Fixed.lean) | Almost every valid inheritance coordinate gives population recovery at fixed lengths. |
| `lem:moment` | `binary_moment` | [Moments](../lean/CorrelatedToB/Moments.lean) | The binary urn functional sends each independent assignment polynomial to its correlated weight. |
| `lem:variation` | `vary_metric` | [Vary](../lean/CorrelatedToB/Vary.lean) | Varying one binary inheritance pair in the open simplex preserves admissibility. |
| `lem:variation` | `transform_history` | [Vary](../lean/CorrelatedToB/Vary.lean) | Applying the urn functional in one coordinate transfers a full history. |
| `thm:transfer` | `linear_transfer` | [Transfer](../lean/CorrelatedToB/Transfer.lean) | Linear identities valid at independent inheritance persist for every admissible correlation vector. |
| `cor:vector` | `local_symmetry` | [Transfer](../lean/CorrelatedToB/Transfer.lean) | Alternative quartet factors agree on a cut under vertex dependent correlation. |
| `cor:vector` | `local_total` | [Transfer](../lean/CorrelatedToB/Transfer.lean) | The distribution of rooted trees has unit mass. |
| `cor:vector` | `local_corner` | [Transfer](../lean/CorrelatedToB/Transfer.lean) | At a deterministic choice the correlation vector disappears. |
| `cor:vector` | `vector_family` | [Transfer](../lean/CorrelatedToB/Transfer.lean) | Vertex dependent factors satisfy the sufficient properties. |
| `lem:law` | `local_dist` | [VectorLaw](../lean/CorrelatedToB/VectorLaw.lean) | The history sum defines a probability law. |
| `lem:law` | `local_strict` | [VectorLaw](../lean/CorrelatedToB/VectorLaw.lean) | Every binary hierarchy has positive probability. |
| `lem:law` | `local_full` | [VectorLaw](../lean/CorrelatedToB/VectorLaw.lean) | All quartet factors are strictly positive. |
| `lem:law` | `local_unique` | [VectorLaw](../lean/CorrelatedToB/VectorLaw.lean) | Each positive mass outcome resolves every quartet. |
| `lem:expansion` | `integrated_expansion` | [Expansion](../lean/CorrelatedToB/Expansion.lean) | Integrating a finite sum of analytic and continuous products preserves analyticity. |
| `lem:kernel` | `distribution_expansion` | [Kernel](../lean/CorrelatedToB/Kernel.lean) | The history sum has a finite expansion in network and latent parameters. |
| `lem:integral` | `integral_cf` | [Integral](../lean/CorrelatedToB/Integral.lean) | The quartet factors of the mixture are the integrals of its factors. |
| `lem:integral` | `integral_family` | [Integral](../lean/CorrelatedToB/Integral.lean) | A compact latent law satisfies the sufficient properties. |
| `lem:integral` | `integral_law` | [Integral](../lean/CorrelatedToB/Integral.lean) | The mixture is normalized and resolves each quartet on its support with positive quartet probabilities. |
| `lem:affine` | `replace_parent` | [Switching](../lean/CorrelatedToB/Switching.lean) | Fixing the only variable choice gives a deterministic parent assignment. |
| `lem:affine` | `one_variable` | [Switching](../lean/CorrelatedToB/Switching.lean) | With a single variable parent pair only its local correlation matters. |
| `lem:affine` | `switch_affine` | [Switching](../lean/CorrelatedToB/Switching.lean) | A parent pair reached by only one selected taxon gives affine interpolation. |
| `lem:gain` | `tree_excess` | [Gain](../lean/CorrelatedToB/Gain.lean) | A displayed quartet has equal alternatives and a quantitative positive excess on its tree. |
| `lem:gain` | `switch_excess` | [Gain](../lean/CorrelatedToB/Gain.lean) | A forced switched quartet has the same lower bound in every mode. |
| `lem:balance` | `balanced_gap` | [Gain](../lean/CorrelatedToB/Gain.lean) | Balancing the lower bounds gives a positive ordered gap. |
| `lem:balance` | `best_margin` | [Gain](../lean/CorrelatedToB/Gain.lean) | The lower bounds permit no larger ordered guarantee. |
| `thm:uniform` | `uniform_witness` | [Gain](../lean/CorrelatedToB/Gain.lean) | One common boundary parameter separates the three entries under every mode at any given positive lengths. |
| `thm:uniform` | `mean_gap` | [Gain](../lean/CorrelatedToB/Gain.lean) | Convex averaging preserves an ordered gap. |
| `thm:uniform` | `integral_gap` | [Gain](../lean/CorrelatedToB/Gain.lean) | Averaging over a compact latent law preserves the gap. |
| `lem:point` | `cut_tail_one` | [Boundary](../lean/CorrelatedToB/Boundary.lean) | The Gaussian upper tail at a nonpositive threshold equals one. |
| `lem:point` | `pure_line` | [Boundary](../lean/CorrelatedToB/Boundary.lean) | Pure counts select the matching line and yield unit cut p-value. |
| `lem:null` | `supported_cut` | [Boundary](../lean/CorrelatedToB/Boundary.lean) | A positive matching probability suffices for cut acceptance and correct line selection. |
| `lem:levels` | `design_levels` | [Sample](../lean/CorrelatedToB/Sample.lean) | The coverage design alone supplies admissible test levels. |
| `lem:tests` | `reject_blob` | [Sample](../lean/CorrelatedToB/Sample.lean) | Every noncut quartet rejects the cut test with probability tending to one. |
| `lem:tests` | `quartet_limit` | [Sample](../lean/CorrelatedToB/Sample.lean) | The tests and likelihood selection give the required events on each quartet. |
| `thm:iid` | `iid_consistency` | [Sample](../lean/CorrelatedToB/Sample.lean) | A supported detectable finite law yields consistency with predetermined missing taxa. |
| `lem:panel` | `panel_factors` | [Panel](../lean/CorrelatedToB/Panel.lean) | The observed factors of a finite mixture are its component averages. |
| `lem:panel` | `panel_dist` | [Panel](../lean/CorrelatedToB/Panel.lean) | The weighted observations give a probability law. |
| `lem:panel` | `panel_unique` | [Panel](../lean/CorrelatedToB/Panel.lean) | Positive mass observations resolve every quartet. |
| `lem:panel` | `panel_family` | [Panel](../lean/CorrelatedToB/Panel.lean) | A finite panel satisfies the sufficient properties. |
| `lem:panel` | `panel_supported` | [Panel](../lean/CorrelatedToB/Panel.lean) | True cut splits have positive probability. |
| `thm:panel` | `panel_consistency` | [Panel](../lean/CorrelatedToB/Panel.lean) | Detectability implies consistency for the mixed observation law. |
| `thm:panel` | `panel_generic` | [Panel](../lean/CorrelatedToB/Panel.lean) | The finite mixture algorithm is consistent for generic parameters. |
| `thm:panel` | `panel_fixed` | [Panel](../lean/CorrelatedToB/Panel.lean) | At every positive length vector the algorithm succeeds for almost all valid inheritance coordinates. |
| `thm:latent` | `integral_consistency` | [Integral](../lean/CorrelatedToB/Integral.lean) | Detectability implies consistency under the integrated tree law. |
| `thm:latent` | `integral_generic` | [Integral](../lean/CorrelatedToB/Integral.lean) | The integrated tree law gives consistency for generic parameters. |
| `thm:latent` | `integral_fixed` | [Integral](../lean/CorrelatedToB/Integral.lean) | At every positive length vector the integrated law gives consistency for almost all valid inheritance coordinates. |
