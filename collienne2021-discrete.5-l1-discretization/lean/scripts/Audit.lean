import TimeTreeLimit.Defs
import TimeTreeLimit.Norms
import TimeTreeLimit.Walks
import TimeTreeLimit.Height
import TimeTreeLimit.IntegerPaths
import TimeTreeLimit.Program
import TimeTreeLimit.Metric
import TimeTreeLimit.UnitGrid
import TimeTreeLimit.Quotient
import TimeTreeLimit.Sharp
import TimeTreeLimit.Main

/-! Supplied runtime audit. Not executed in this source review. -/

#print axioms TimeTreeLimit.l1_nonneg
#print axioms TimeTreeLimit.l1_self
#print axioms TimeTreeLimit.l1_symm
#print axioms TimeTreeLimit.l1_triangle
#print axioms TimeTreeLimit.l1_scale
#print axioms TimeTreeLimit.l1_translate
#print axioms TimeTreeLimit.l2_nonneg
#print axioms TimeTreeLimit.l2_self
#print axioms TimeTreeLimit.l2_symm
#print axioms TimeTreeLimit.l2_sq
#print axioms TimeTreeLimit.l2_le_l1
#print axioms TimeTreeLimit.l1_le_sqrt_mul_l2
#print axioms TimeTreeLimit.l2_triangle
#print axioms TimeTreeLimit.walk_cost_comparison
#print axioms TimeTreeLimit.walk_cost_nonneg
#print axioms TimeTreeLimit.walk_projection_lower
#print axioms TimeTreeLimit.translated_l1
#print axioms TimeTreeLimit.translated_l2
#print axioms TimeTreeLimit.distance_in_one_chamber
#print axioms TimeTreeLimit.cone_translate
#print axioms TimeTreeLimit.sharp_dimension_example
#print axioms TimeTreeLimit.distance_norm_comparison
#print axioms TimeTreeLimit.root_raise_cone
#print axioms TimeTreeLimit.root_raise_l1
#print axioms TimeTreeLimit.root_raise_l2
#print axioms TimeTreeLimit.sharp_single_coordinate
#print axioms TimeTreeLimit.no_scalar_conversion
#print axioms TimeTreeLimit.quantize_valid
#print axioms TimeTreeLimit.slack_cone
#print axioms TimeTreeLimit.quantize_facet
#print axioms TimeTreeLimit.slack_facet
#print axioms TimeTreeLimit.l1_slack
#print axioms TimeTreeLimit.roundedSlack_formula
#print axioms TimeTreeLimit.roundedSlack_error
#print axioms TimeTreeLimit.roundedSlack_l1_error
#print axioms TimeTreeLimit.roundedSlack_cone
#print axioms TimeTreeLimit.quantize_segment_bound
#print axioms TimeTreeLimit.walkError_nonneg
#print axioms TimeTreeLimit.liftWalk_cost_bound
#print axioms TimeTreeLimit.projectGridWalk_cost_bound
#print axioms TimeTreeLimit.appendWalk_cost
#print axioms TimeTreeLimit.closeGridWalk_cost_bound
#print axioms TimeTreeLimit.walkCost_l1_nonneg
#print axioms TimeTreeLimit.distance_l1_le_walk
#print axioms TimeTreeLimit.distance_l1_endpoint_bound
#print axioms TimeTreeLimit.distance_l1_endpoints_lipschitz
#print axioms TimeTreeLimit.le_of_scaled_small_errors
#print axioms TimeTreeLimit.distance_eq_grid_limit
#print axioms TimeTreeLimit.clip_clock_cone
#print axioms TimeTreeLimit.clip_clock_fixed
#print axioms TimeTreeLimit.clip_abs_le
#print axioms TimeTreeLimit.clip_l1_le
#print axioms TimeTreeLimit.clip_l2_le
#print axioms TimeTreeLimit.clip_walk_bounded
#print axioms TimeTreeLimit.clip_walk_cost
#print axioms TimeTreeLimit.bounded_competitor
#print axioms TimeTreeLimit.clockSteps_cast
#print axioms TimeTreeLimit.lower_leftmost_valid
#print axioms TimeTreeLimit.raise_rightmost_valid
#print axioms TimeTreeLimit.lower_potential
#print axioms TimeTreeLimit.raise_potential
#print axioms TimeTreeLimit.decreasing_clock_step
#print axioms TimeTreeLimit.integer_manhattan_expansion
#print axioms TimeTreeLimit.max_translate
#print axioms TimeTreeLimit.stair_embed
#print axioms TimeTreeLimit.step_clock_stair
#print axioms TimeTreeLimit.step_cost_stair
#print axioms TimeTreeLimit.execute_stair
#print axioms TimeTreeLimit.grid_program_decomposition
#print axioms TimeTreeLimit.continuous_step_clock
#print axioms TimeTreeLimit.continuous_step_cost
#print axioms TimeTreeLimit.continuous_execute
#print axioms TimeTreeLimit.continuous_value
#print axioms TimeTreeLimit.max_scale
#print axioms TimeTreeLimit.step_clock_scale
#print axioms TimeTreeLimit.step_cost_scale
#print axioms TimeTreeLimit.execute_scale
#print axioms TimeTreeLimit.value_scale
#print axioms TimeTreeLimit.step_clock_translate
#print axioms TimeTreeLimit.step_cost_translate
#print axioms TimeTreeLimit.execute_translate
#print axioms TimeTreeLimit.value_translate
#print axioms TimeTreeLimit.max_close
#print axioms TimeTreeLimit.difference_close
#print axioms TimeTreeLimit.step_clock_close
#print axioms TimeTreeLimit.step_cost_close
#print axioms TimeTreeLimit.execute_close
#print axioms TimeTreeLimit.scaled_grid_program
#print axioms TimeTreeLimit.grid_value_error
#print axioms TimeTreeLimit.grid_value_small_error
#print axioms TimeTreeLimit.distance_eq_value
#print axioms TimeTreeLimit.ranked_tree_l1_value
#print axioms TimeTreeLimit.grid_distance_decomposition
#print axioms TimeTreeLimit.centered_clock_cone
#print axioms TimeTreeLimit.centered_clock_error
#print axioms TimeTreeLimit.centered_clock_l1_error
#print axioms TimeTreeLimit.rounded_centered
#print axioms TimeTreeLimit.corrected_grid_value
#print axioms TimeTreeLimit.walk_exists_from_source
#print axioms TimeTreeLimit.corrected_grid_error
#print axioms TimeTreeLimit.uncorrected_grid_interval
#print axioms TimeTreeLimit.euclidean_value_certificate
#print axioms TimeTreeLimit.prependClockPath_cost
#print axioms TimeTreeLimit.expandGridWalk_cost
#print axioms TimeTreeLimit.unit_clock_step_l1
#print axioms TimeTreeLimit.compressUnitGridWalk_cost
#print axioms TimeTreeLimit.grid_minimum_iff_unit_minimum
#print axioms TimeTreeLimit.distance_eq_value_from_unit
#print axioms TimeTreeLimit.chamber_adj_symm
#print axioms TimeTreeLimit.reverseWalk_l1_cost
#print axioms TimeTreeLimit.distance_l1_prepend_bound
#print axioms TimeTreeLimit.distance_l1_append_bound
#print axioms TimeTreeLimit.zero_refinement_invariance
#print axioms TimeTreeLimit.floor_of_bounds
#print axioms TimeTreeLimit.near_source_cone
#print axioms TimeTreeLimit.near_target_translate
#print axioms TimeTreeLimit.near_source_floor
#print axioms TimeTreeLimit.near_target_floor
#print axioms TimeTreeLimit.near_centered_translate
#print axioms TimeTreeLimit.sharp_rounding_family
#print axioms TimeTreeLimit.sharp_rounding_coefficient
#print axioms TimeTreeLimit.ranked_l1_from_unit
#print axioms TimeTreeLimit.exact_scaled_decomposition
#print axioms TimeTreeLimit.ranked_corrected_grid_error
#print axioms TimeTreeLimit.ranked_euclidean_certificate
