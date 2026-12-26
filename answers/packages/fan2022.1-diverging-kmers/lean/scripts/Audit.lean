import DivergingKmers.Boundary
import DivergingKmers.BoundaryProbability
import DivergingKmers.Covariance
import DivergingKmers.Decoder
import DivergingKmers.Defs
import DivergingKmers.Edges
import DivergingKmers.FiniteLaw
import DivergingKmers.Growth
import DivergingKmers.Main
import DivergingKmers.PairLaw
import DivergingKmers.Realization
import DivergingKmers.Solution

/-! Future axiom-dependency report for every public proof declaration and all Solution targets.
Comparator separately enforces its permitted-axiom list. -/

#print axioms DivergingKmers.histogram_eval
#print axioms DivergingKmers.spectrum_eval
#print axioms DivergingKmers.prefix_block
#print axioms DivergingKmers.suffix_block
#print axioms DivergingKmers.spectrum_flow
#print axioms DivergingKmers.negative_flow_suffix
#print axioms DivergingKmers.negative_flow_iff
#print axioms DivergingKmers.zero_flow_iff
#print axioms DivergingKmers.spectrum_lag
#print axioms DivergingKmers.recovered_feature_eq
#print axioms DivergingKmers.periodic_unique
#print axioms DivergingKmers.periodicExtend_valid
#print axioms DivergingKmers.periodicSeed_injective
#print axioms DivergingKmers.periodicSeed_surjective
#print axioms DivergingKmers.periodic_card
#print axioms DivergingKmers.periodic_iff_endpoints
#print axioms DivergingKmers.uniformWordWeight_nonnegative
#print axioms DivergingKmers.uniformWordWeight_normalized
#print axioms DivergingKmers.uniform_periodic_mass
#print axioms DivergingKmers.pairIID_left_event
#print axioms DivergingKmers.pairIID_right_event
#print axioms DivergingKmers.pair_left_boundary_mass
#print axioms DivergingKmers.pair_right_boundary_mass
#print axioms DivergingKmers.pair_boundary_collision_bound
#print axioms DivergingKmers.fiberMoment_card
#print axioms DivergingKmers.fiber_same_diagonal
#print axioms DivergingKmers.fiber_same_offdiagonal_card
#print axioms DivergingKmers.fiber_same_offdiagonal_le
#print axioms DivergingKmers.covariance_diagonal_bound
#print axioms DivergingKmers.fiber_disjoint_exact
#print axioms DivergingKmers.fiber_touch_contribution_le
#print axioms DivergingKmers.covariance_distinct_bound
#print axioms DivergingKmers.averaged_variance_bound
#print axioms DivergingKmers.boundaryCollision_iff_zero_flow
#print axioms DivergingKmers.boundaryCollision_iff_no_negative_flow
#print axioms DivergingKmers.boundaryCollision_periodic
#print axioms DivergingKmers.uniform_boundary_mass
#print axioms DivergingKmers.pair_boundary_mass_bound
#print axioms DivergingKmers.decodedLagFeature_eq
#print axioms DivergingKmers.decodedPair_eq_actual
#print axioms DivergingKmers.decoded_pair_risk
#print axioms DivergingKmers.edge_card
#print axioms DivergingKmers.edge_injective
#print axioms DivergingKmers.edge_disjoint_iff
#print axioms DivergingKmers.edge_match_same
#print axioms DivergingKmers.edge_match_distinct
#print axioms DivergingKmers.distinct_edges
#print axioms DivergingKmers.disjoint_match_unique
#print axioms DivergingKmers.match_other_unique
#print axioms DivergingKmers.fiber_card_le_two
#print axioms DivergingKmers.touch_count_le_four
#print axioms DivergingKmers.symmDiff_card_disjoint
#print axioms DivergingKmers.symmDiff_card_touch
#print axioms DivergingKmers.expect_const
#print axioms DivergingKmers.expect_add
#print axioms DivergingKmers.expect_sub
#print axioms DivergingKmers.expect_smul
#print axioms DivergingKmers.expect_sum
#print axioms DivergingKmers.expect_nonnegative
#print axioms DivergingKmers.second_central_moment
#print axioms DivergingKmers.finite_chebyshev
#print axioms DivergingKmers.event_mono
#print axioms DivergingKmers.event_union
#print axioms DivergingKmers.event_family_union
#print axioms DivergingKmers.decoded_error_transfer
#print axioms DivergingKmers.clip_error
#print axioms DivergingKmers.finite_budget_tendsto_zero
#print axioms DivergingKmers.selectedR_tendsto_atTop
#print axioms DivergingKmers.selectedL_tendsto_atTop
#print axioms DivergingKmers.riskBudget_tendsto_zero
#print axioms DivergingKmers.simultaneous_consistency
#print axioms DivergingKmers.event_pushLaw
#print axioms DivergingKmers.simultaneous_decoded_risk
#print axioms DivergingKmers.endpoints_ordered
#print axioms DivergingKmers.endpoints_complete
#print axioms DivergingKmers.pairIndex_card
#print axioms DivergingKmers.simultaneous_nleaf_risk
#print axioms DivergingKmers.event_le_one
#print axioms DivergingKmers.simultaneous_nleaf_risk_clipped
#print axioms DivergingKmers.selected_parameters
#print axioms DivergingKmers.riskBudget_selected
#print axioms DivergingKmers.site_nonnegative
#print axioms DivergingKmers.site_normalized
#print axioms DivergingKmers.character_as_full_product
#print axioms DivergingKmers.character_mul
#print axioms DivergingKmers.site_character_sum
#print axioms DivergingKmers.iid_character_moment
#print axioms DivergingKmers.iid_four_character_moment
#print axioms DivergingKmers.finiteEdge_image
#print axioms DivergingKmers.finiteEdge_symmDiff_image
#print axioms DivergingKmers.finiteEdge_character
#print axioms DivergingKmers.finiteLag_eq_lagSum
#print axioms DivergingKmers.finite_edge_moment
#print axioms DivergingKmers.finite_four_moment
#print axioms DivergingKmers.lagProduct_mean
#print axioms DivergingKmers.lagProduct_second_moment
#print axioms DivergingKmers.lagProduct_covariance
#print axioms DivergingKmers.actual_mean
#print axioms DivergingKmers.actual_mean_square_identity
#print axioms DivergingKmers.actual_mean_square_bound
#print axioms DivergingKmers.actual_tail_bound
#print axioms DivergingKmers.actual_clipped_tail_bound

#print axioms DivergingKmersChallenge.spectrum_flow
#print axioms DivergingKmersChallenge.recovered_feature_eq
#print axioms DivergingKmersChallenge.uniform_periodic_mass
#print axioms DivergingKmersChallenge.iid_character_moment
#print axioms DivergingKmersChallenge.edge_match_same
#print axioms DivergingKmersChallenge.edge_match_distinct
#print axioms DivergingKmersChallenge.actual_mean
#print axioms DivergingKmersChallenge.actual_mean_square_identity
#print axioms DivergingKmersChallenge.actual_mean_square_bound
#print axioms DivergingKmersChallenge.decoded_pair_risk
#print axioms DivergingKmersChallenge.boundaryCollision_iff_no_negative_flow
#print axioms DivergingKmersChallenge.selected_parameters
#print axioms DivergingKmersChallenge.simultaneous_nleaf_risk_clipped
#print axioms DivergingKmersChallenge.riskBudget_tendsto_zero
#print axioms DivergingKmersChallenge.simultaneous_consistency

#print axioms DivergingKmers.extendSample_apply
#print axioms DivergingKmers.finiteEdge_card
#print axioms DivergingKmers.finiteEdge_eq_iff
#print axioms DivergingKmers.sign_sq
