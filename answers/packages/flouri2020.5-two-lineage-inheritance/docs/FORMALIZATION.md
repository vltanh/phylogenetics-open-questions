# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/InheritanceMoments/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/InheritanceMoments/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/InheritanceMoments/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Complete routing counts (`thm:counts`) | [Moments](../lean/InheritanceMoments/Moments.lean) | `integrable_continuous`, `moment_zero`, `mixedMoment_zero_right`, `mixedMoment_step`, `mixedMoment_eq_of_sameMoments`, `sameMoments_of_exact_mixed`, `countMass_eq`, `counts_iff_moments`, `countProbability_nonneg`, `countProbability_total`, `countMass_nonneg`, `countMass_total` |
| Labelled choices (`lem:flags`) | [Flags](../lean/InheritanceMoments/Flags.lean) | `flag_size`, `flag_probability`, `flag_total`, `flag_average` |
| Observation likelihood (`thm:bridge`) | [Moments](../lean/InheritanceMoments/Moments.lean) | `routingAverage_eq`, `routingAverage_eq_of_sameMoments` |
| Observation likelihood (`thm:bridge`) | [Genealogy](../lean/InheritanceMoments/Genealogy.lean) | `genealogyAverage_eq`, `genealogyAverage_eq_of_sameMoments` |
| Joint moments (`lem:joint`) | [Joint](../lean/InheritanceMoments/Joint.lean) | `monomial_nonneg`, `monomial_add`, `monomial_continuous`, `monomial_integrable`, `joint_nonneg`, `joint_independent`, `average_expansion`, `product_expansion`, `independent_equivalence` |
| Beta and point masses (`lem:beta`) | [Beta](../lean/InheritanceMoments/Beta.lean) | `beta_density`, `beta_integral`, `beta_shift`, `beta_mixed`, `beta_left`, `beta_right`, `beta_recurrence` |
| Beta and point masses (`lem:beta`) | [Mixture](../lean/InheritanceMoments/Mixture.lean) | `fixed_mixed` |
| Local class mixture (`lem:mixture`) | [Mixture](../lean/InheritanceMoments/Mixture.lean) | `mixture_probability`, `mixture_moment` |
| Single-site characters (`lem:sites`) | [Sites](../lean/InheritanceMoments/Sites.lean) | `sign_product`, `character_product`, `character_identity`, `character_sum`, `character_orthogonal`, `substitution_split`, `substitution_stochastic`, `substitution_eigen`, `active_subadditive` |
| Blocks and inversion (`lem:blocks`) | [Sites](../lean/InheritanceMoments/Sites.lean) | `block_product`, `block_loss`, `block_eigen`, `uniform_root`, `block_orthogonal`, `inversion` |
| Blocks and inversion (`lem:blocks`) | [Profiles](../lean/InheritanceMoments/Profiles.lean) | `root_character`, `forced_mode` |
| Character on a genealogy (`thm:tree`) | [Tree](../lean/InheritanceMoments/Tree.lean) | `tree_eigen`, `tree_character` |
| Profile grouping and convolution (`lem:profile`) | [Profiles](../lean/InheritanceMoments/Profiles.lean) | `profile_sum`, `profile_convolution` |
| Strict decrease at a merger (`lem:drop`) | [Epoch](../lean/InheritanceMoments/Epoch.lean) | `one_merge_drop` |
| Strict decrease at a merger (`lem:drop`) | [Tree](../lean/InheritanceMoments/Tree.lean) | `merger_loss` |
| Waiting-time integration (`lem:wait`) | [Epoch](../lean/InheritanceMoments/Epoch.lean) | `wait_mode`, `root_mode`, `evaluate_append`, `evaluate_cons`, `evaluate_continuous`, `evaluate_flat`, `wait_add`, `lift_modes` |
| Finite epoch expansion (`thm:epoch`) | [Epoch](../lean/InheritanceMoments/Epoch.lean) | `spectral_bound`, `spectrum_exact` |
| Compiling layers (`lem:layers`) | [Engine](../lean/InheritanceMoments/Engine.lean) | `atom_product`, `route_action`, `read_merge`, `read_waves`, `time_action`, `extend_value`, `run_exact`, `layer_expansion` |
| Integrated DNA likelihood (`thm:msci`) | [Engine](../lean/InheritanceMoments/Engine.lean) | `msci_average` |
| Integrated DNA likelihood (`thm:msci`) | [Mixture](../lean/InheritanceMoments/Mixture.lean) | `mixture_layers`, `layers_continuous`, `msci_dna` |
| Substitution increments (`lem:shift`) | [Substitution](../lean/InheritanceMoments/Substitution.lean) | `folded_label`, `grouped_label`, `character_shift`, `translate_character`, `shift_involution`, `substitution_increment`, `transform_shift`, `branch_transform`, `ancestral_transform` |
| Substitution increments (`lem:shift`) | [Population](../lean/InheritanceMoments/Population.lean) | `branch_at_mode` |
| Exchanging transforms and integration (`lem:exchange`) | [Substitution](../lean/InheritanceMoments/Substitution.lean) | `transform_add`, `transform_list`, `transform_continuous_iff`, `transform_interval`, `transform_integral` |
| Transforms of finite and root recursions (`lem:epochs`) | [Population](../lean/InheritanceMoments/Population.lean) | `positive_root`, `root_transform`, `merger_continuous`, `epoch_transform` |
| Direct nucleotide likelihood (`thm:direct`) | [Population](../lean/InheritanceMoments/Population.lean) | `stage_transform`, `population_transform`, `msci_nucleotides` |
| Posterior calculation (`lem:posterior`) | [Flags](../lean/InheritanceMoments/Flags.lean) | `posterior_total`, `outside_eq`, `posterior_moment` |
| Numerical enclosures (`lem:bands`) | [Bounds](../lean/InheritanceMoments/Bounds.lean) | `taylor_enclosure`, `outward_enclosure`, `signed_enclosure`, `product_enclosure`, `double_enclosure`, `quotient_enclosure`, `sum_enclosure`, `variance_enclosure` |
| Moment bounds (`lem:moment`) | [Moments](../lean/InheritanceMoments/Moments.lean) | `integral_quadratic`, `moment_nonneg`, `mean_le_one`, `second_le_mean`, `variance_eq_integral`, `variance_nonneg`, `mean_sq_le_second` |
| Two-lineage pulse (`lem:pulse`) | [Pulse](../lean/InheritanceMoments/Pulse.lean) | `sum_history`, `historyWeight_total`, `historyWeight_nonneg`, `pulseLikelihood_nonneg`, `pulseLikelihood_total`, `historyWeight_quadratic`, `continuous_historyWeight`, `historyAverage_eq`, `pulseAverage_eq`, `pulseAverage_eq_of_moments`, `oneAverage_eq`, `multilocus_equivalence` |
| Positive quadrature (`thm:quadrature`) | [Compression](../lean/InheritanceMoments/Compression.lean) | `second_zero_of_mean_zero`, `second_pos_of_mean_ne_zero`, `supportPoint_nonneg`, `supportPoint_le_one`, `supportWeight_nonneg`, `supportWeight_le_one`, `compressed_mean`, `compressed_second`, `twoPoint_moment`, `project_support`, `compressed_sameMoments`, `two_atom_representation`, `two_call_reduction` |
| Positive quadrature (`thm:quadrature`) | [Pulse](../lean/InheritanceMoments/Pulse.lean) | `zero_variance_single_call` |
| Strictly interior quadrature (`thm:interior`) | [Interior](../lean/InheritanceMoments/Interior.lean) | `interior_bounds`, `interior_moments`, `twoNode_moment`, `interior_two_call_reduction` |
| Genealogical observations and variance (`thm:observations`) | [Pulse](../lean/InheritanceMoments/Pulse.lean) | `withinProbability_from_history`, `crossProbability_from_route`, `crossAverage_eq`, `withinAverage_eq`, `variance_effect`, `variance_detectable`, `recover_moments`, `observables_iff_moments` |
| Indistinguishable interior laws (`lem:example`) | [Compression](../lean/InheritanceMoments/Compression.lean) | `examples_sameMoments`, `examples_distinct`, `example_atoms_interior`, `distinct_indistinguishable_laws` |
| Pair response (`lem:response`) | [Design](../lean/InheritanceMoments/Design.lean) | `pair_contrast`, `response_eq` |
| Separation of lag transforms (`lem:lag`) | [Design](../lean/InheritanceMoments/Design.lean) | `wait_event`, `lag_integrable`, `lag_lower`, `lag_upper` |
| Positive top coefficient (`lem:positive`) | [Design](../lean/InheritanceMoments/Design.lean) | `contrast_positive`, `response_positive` |
| Difference at the highest degree (`lem:top`) | [Design](../lean/InheritanceMoments/Design.lean) | `mixed_top`, `routing_top`, `score_top` |
| Observable moment recovery (`thm:design`) | [Design](../lean/InheritanceMoments/Design.lean) | `design_iff` |

## Definitions and scope

[Defs](../lean/InheritanceMoments/Defs.lean), [ExtendedDefs](../lean/InheritanceMoments/ExtendedDefs.lean) and [AuxDefs](../lean/InheritanceMoments/AuxDefs.lean) define laws, routing, genealogical integrals and quadrature. [LawDefs](../lean/InheritanceMoments/LawDefs.lean) and [MixtureDefs](../lean/InheritanceMoments/MixtureDefs.lean) describe the laws for multiple pulses and the mixture evaluation.

[SiteDefs](../lean/InheritanceMoments/SiteDefs.lean) uses a pair of bits for each DNA base. [TreeDefs](../lean/InheritanceMoments/TreeDefs.lean) defines a tree of block labels with unary substitution segments and binary forks. Its conditional recursion yields the exponential in `tree_character`. [EpochDefs](../lean/InheritanceMoments/EpochDefs.lean) uses `firstMerger` for equation (1), with an explicit merger budget. [EngineDefs](../lean/InheritanceMoments/EngineDefs.lean) records the destination, counts, signed coefficient and exposure of each contribution.

In `msci_average`, the input is a list of linear transitions. The time and routing identities `time_action` and `route_action` specify their biological uses. In `msci_dna`, the transform of the conditional distribution is supplied as `h`. Equation (2) follows by finite inversion and integration.

[PopulationDefs](../lean/InheritanceMoments/PopulationDefs.lean) defines a separate recursion on DNA probabilities. Every descendant of a lineage at a given site receives the same mutation increment. [Substitution](../lean/InheritanceMoments/Substitution.lean) calculates the transform of this operator and exchanges the transform with integration. [Population](../lean/InheritanceMoments/Population.lean) proves the finite and infinite recursions and the transform hypothesis under the stated loss conditions. Its theorem `msci_nucleotides` starts directly with the DNA recursion. The output of the [reference implementation](../checks/msci.py) is checked against a direct [nucleotide-space calculation](../checks/verify_msci.py).

[DesignDefs](../lean/InheritanceMoments/DesignDefs.lean) defines the experiment and its conditional response. The bit `true` denotes a left choice. The hypothesis `Separated` describes the residual lag of each donor pair and a coupling to the exponential waiting times in the uninterrupted left population. The statistic `score` takes the earlier-merger coefficients as inputs. In `design_iff` the rates, survival probabilities and coefficients are common to both candidate laws. Equality of the expected scores identifies their moments at the prescribed orders.

The manuscript applies these identities to MSci by conditioning on a continuous Kingman genealogy. Lean starts with the conditional recurrences. The nucleotide theorem derives the conditional Fourier coordinates from those recurrences. It requires losses to decrease at mergers in finite epochs and to be positive at active root states. The design assumes nonnegative measurable lags, separated arms, fast independent exponential waits and positive survival. Construction of the underlying network process, Python state enumeration, adaptive precision loop and experimental checks lie outside the Lean proofs.
