# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/LogDetBound/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/LogDetBound/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/LogDetBound/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Matrix exponential (`lem:exp`) | [Clock](../lean/LogDetBound/Clock.lean) | `exp_series`, `exp_null_vector`, `powers_nonneg`, `exp_entry_pos`, `exp_shift` |
| Stationary transition (`lem:clock`) | [Marginal](../lean/LogDetBound/Marginal.lean) | `positive_stationary` |
| Stationary transition (`lem:clock`) | [Clock](../lean/LogDetBound/Clock.lean) | `transition_positive`, `transition_zero`, `transition_kernel`, `transition_compose`, `transition_unit` |
| Ordered pair kernels (`lem:site`) | [Site](../lean/LogDetBound/Site.lean) | `row_variance`, `kernel_contraction`, `diagonal_square`, `pair_bilinear`, `pair_square`, `pair_monotone`, `pair_marginal_bound`, `pair_strict`, `pair_symmetric`, `pair_positive` |
| Ordered pair kernels (`lem:site`) | [Marginal](../lean/LogDetBound/Marginal.lean) | `pair_row` |
| Ordered pair kernels (`lem:site`) | [Comparison](../lean/LogDetBound/Comparison.lean) | `pair_separation`, `pair_comparison` |
| Averaging the routes (`lem:route`) | [Routes](../lean/LogDetBound/Routes.lean) | `selection_bound`, `selection_positive`, `selection_constant`, `outgroup_time_pos`, `sister_time_pos`, `sister_expansion`, `cross_expansion`, `conditional_symmetry`, `sister_entry_pos`, `sister_ceiling`, `cross_strict` |
| Averaging the routes (`lem:route`) | [Marginal](../lean/LogDetBound/Marginal.lean) | `conditional_rows`, `cross_entry_pos` |
| Common tail bound (`lem:floor`) | [Routes](../lean/LogDetBound/Routes.lean) | `sister_floor`, `cross_formula`, `quadratic_expand`, `conditional_floor`, `conditional_block_nonneg`, `conditional_block_strict` |
| Integration and strict order (`lem:integrate`) | [Rigidity](../lean/LogDetBound/Rigidity.lean) | `symmetric_positive` |
| Integration and strict order (`lem:integrate`) | [Mixture](../lean/LogDetBound/Mixture.lean) | `average_strict`, `average_bilinear`, `average_marginal`, `positive_marginal`, `average_block`, `average_symmetry` |
| Integration and strict order (`lem:integrate`) | [Comparison](../lean/LogDetBound/Comparison.lean) | `average_trace`, `average_pair_positive`, `average_pair_order` |
| Probability normalization (`lem:prob`) | [Marginal](../lean/LogDetBound/Marginal.lean) | `entry_integrable`, `site_integrable`, `network_rows`, `network_total` |
| Population block (`lem:network`) | [Mixture](../lean/LogDetBound/Mixture.lean) | `network_ceiling`, `network_cross_strict`, `network_entry_pos`, `network_block_nonneg`, `network_block_strict` |
| Population block (`lem:network`) | [Triangle](../lean/LogDetBound/Triangle.lean) | `network_positive`, `network_separation` |
| Identity comparison (`lem:unit`) | [MatrixBound](../lean/LogDetBound/MatrixBound.lean) | `unit_rigidity`, `one_le_det_of_sub_one_posSemidef` |
| Schur comparison and equality (`lem:schur`) | [MatrixBound](../lean/LogDetBound/MatrixBound.lean) | `schur_rigidity` |
| Schur comparison and equality (`lem:schur`) | [Rigidity](../lean/LogDetBound/Rigidity.lean) | `block_schur`, `block_equality`, `strict_block_bound`, `strict_ceiling` |
| Strict distance inequality (`thm:strict`) | [Rigidity](../lean/LogDetBound/Rigidity.lean) | `distance_interval`, `normalize_interval` |
| Strict distance inequality (`thm:strict`) | [Triangle](../lean/LogDetBound/Triangle.lean) | `network_determinants`, `network_distances`, `normalized_triangle_strict` |
| First successful merger (`lem:merger`) | [Population](../lean/LogDetBound/Population.lean) | `attempt_range`, `attempt_min`, `path_draw`, `path_law` |
| The triangle region (`thm:triangle`) | [Population](../lean/LogDetBound/Population.lean) | `population_law`, `population_marginal`, `population_triangle` |
| The triangle region (`thm:triangle`) | [Ranges](../lean/LogDetBound/Ranges.lean) | `triangle_range` |
| Order and determinant ratios (`lem:order`) | [Order](../lean/LogDetBound/Order.lean) | `factor_positive`, `whiten`, `determinant_order`, `inverse_order`, `shift_identity`, `add_ratio`, `determinant_blend` |
| Chord bound (`lem:chord`) | [Order](../lean/LogDetBound/Order.lean) | `chord_product`, `eigen_shift`, `determinant_chord` |
| Strict interpolation (`lem:blend`) | [Ranges](../lean/LogDetBound/Ranges.lean) | `rises_trans`, `rises_positive`, `rises_det`, `blend_rises`, `blend_between`, `ratio_interval`, `ratio_order`, `coordinate_ratio` |
| Tree and 4-cycle bounds (`thm:four`) | [Ranges](../lean/LogDetBound/Ranges.lean) | `tree_range`, `blend_chord`, `balanced_range`, `skew_product`, `skew_range` |
| Contrast model (`lem:proj`) | [Projectors](../lean/LogDetBound/Projectors.lean) | `mean_norm`, `contrast_norm`, `contrast_zero`, `projector_rank`, `mean_projector`, `fast_projector`, `orthogonal_pair`, `kernel_det`, `kernel_sum`, `generator_action`, `generator_trace`, `generator_row`, `generator_symmetry`, `generator_positive`, `rate_witness` |
| From an age to a ratio (`lem:modes`) | [Spectrum](../lean/LogDetBound/Spectrum.lean) | `exp_eigenmatrix`, `exp_generator`, `pair_modes`, `ratio_modes` |
| From an age to a ratio (`lem:modes`) | [MeanModes](../lean/LogDetBound/MeanModes.lean) | `kernel_mean`, `decay_integrable`, `population_ratio` |
| Population transforms (`lem:laplace`) | [PopulationModes](../lean/LogDetBound/PopulationModes.lean) | `mode_integral`, `stretch_integral` |
| Ages and interpolation (`lem:age`) | [Ages](../lean/LogDetBound/Ages.lean) | `mode_inverse`, `age_order`, `age_positive`, `mode_root`, `age_average` |
| Ages and interpolation (`lem:age`) | [ModeOrder](../lean/LogDetBound/ModeOrder.lean) | `mode_bounds`, `mode_order`, `between_bounds` |
| Tree and skew witnesses (`thm:linear`) | [Ages](../lean/LogDetBound/Ages.lean) | `tree_markers`, `tree_witness`, `skew_markers`, `skew_witness` |
| Tree and skew witnesses (`thm:linear`) | [Aperture](../lean/LogDetBound/Aperture.lean) | `tree_inside`, `skew_inside` |
| Triangle witness bounds (`lem:early`) | [ModeOrder](../lean/LogDetBound/ModeOrder.lean) | `stretch_bounds`, `hybrid_bounds`, `triangle_inside` |
| Triangle construction (`thm:early`) | [TriangleWitness](../lean/LogDetBound/TriangleWitness.lean) | `stretch_limit`, `early_limit`, `early_rate`, `triangle_markers`, `triangle_witness` |
| Balanced construction (`thm:balanced`) | [Balanced](../lean/LogDetBound/Balanced.lean) | `top_ratio`, `balanced_peak`, `top_continuous`, `balanced_continuous`, `balanced_parameters`, `balanced_arm`, `balanced_witness` |
| Balanced construction (`thm:balanced`) | [Aperture](../lean/LogDetBound/Aperture.lean) | `product_chord`, `balanced_bracket`, `balanced_inside` |
| Distance classification (`thm:raw`) | [Aperture](../lean/LogDetBound/Aperture.lean) | `raw_ranges` |
| Distance classification (`thm:raw`) | [Distances](../lean/LogDetBound/Distances.lean) | `coordinate_order`, `coordinate_equal`, `coordinate_one`, `coordinate_sum`, `distances_iff` |
| Simplex regions (`cor:simplex`) | [Distances](../lean/LogDetBound/Distances.lean) | `cone_scale`, `coordinate_half`, `normalized_iff`, `triangle_simplex` |
| Finite second moment (`lem:moment`) | [Moments](../lean/LogDetBound/Moments.lean) | `expect_nonneg`, `expect_sum`, `expect_square_sum`, `expect_square_add`, `sum_same_or_other`, `score_second_moment`, `nonneg_of_nat_quadratics`, `replicated_block_nonnegative` |
| Replicable moments (`thm:replication`) | [MatrixBound](../lean/LogDetBound/MatrixBound.lean) | `bilinear_single`, `replicated_symmetric`, `replicated_block_posSemidef`, `replicated_schur_posSemidef`, `replicated_principal_minor_nonnegative`, `replicated_determinant_bound` |
| Replicable moments (`thm:replication`) | [Main](../lean/LogDetBound/Main.lean) | `replicated_det_pos`, `replicated_logDet_bound`, `normalized_sister_le_half`, `beyond_half_not_replicable` |

## Definitions and scope


[ClockDefs](../lean/LogDetBound/ClockDefs.lean) defines a stationary generator, its transition matrix and the joint site matrix for a merger in clock units. [PopulationDefs](../lean/LogDetBound/PopulationDefs.lean) uses potential mergers in generations. [DrawDefs](../lean/LogDetBound/DrawDefs.lean) uses the minimum time on each path and entrywise integrals over arbitrary mixtures. The conclusion `population_triangle` assumes almost everywhere measurable conditional site probabilities.

[RangeDefs](../lean/LogDetBound/RangeDefs.lean) defines the rooted shapes and regions in determinant ratios. The matrix comparison `rises A B` means that $B-A$ is nonzero and positive semidefinite. [BasisDefs](../lean/LogDetBound/BasisDefs.lean) gives the projections and uniform reversible generator used in the constructions.

[ModeDefs](../lean/LogDetBound/ModeDefs.lean) defines scalar witnesses in terms of population sizes, ages, parental probabilities and decay rates. The alphabet size is $m+2$. [DistanceDefs](../lean/LogDetBound/DistanceDefs.lean) defines `realized` by these witnesses, and `normalized` by positive rescaling. The equivalences are `raw_ranges`, `distances_iff` and `normalized_iff`.

[Defs](../lean/LogDetBound/Defs.lean) supplies the separate finite probability laws and [LogDefs](../lean/LogDetBound/LogDefs.lean) the equal-marginal logDet distance.

The formalization starts at the pair experiments, ordered matrices and explicit scalar witnesses. The manuscript uses the source model to restrict a genealogy to a pair, interpret the topology and implement the age and population choices on each network. Construction of a graph-valued coalescent, its sampling consistency theorem, numerical examples and Python checks are outside the kernel proofs.
