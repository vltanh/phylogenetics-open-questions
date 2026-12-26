import ShrinkingEdge.Main

namespace ShrinkingEdgeChallenge

open ShrinkingEdge Filter Topology
open scoped BigOperators
noncomputable section

alias likelihood_support := ShrinkingEdge.likelihood_support
alias likelihood_log_score := ShrinkingEdge.likelihood_log_score
alias likelihood_affinity := ShrinkingEdge.likelihood_affinity
alias likelihood_hellinger_bound := ShrinkingEdge.likelihood_hellinger_bound
alias likelihood_l1_bound := ShrinkingEdge.likelihood_l1_bound
alias expected_count := ShrinkingEdge.expected_count
alias expected_count_square := ShrinkingEdge.expected_count_square
alias expected_pearson := ShrinkingEdge.expected_pearson
alias bad_fit_risk := ShrinkingEdge.bad_fit_risk
alias kernel_comp := ShrinkingEdge.kernel_comp
alias quartetLaw_isLaw := ShrinkingEdge.quartetLaw_isLaw
alias quartetLaw_pos := ShrinkingEdge.quartetLaw_pos
alias quartet_correlations := ShrinkingEdge.quartet_correlations
alias gap2_true := ShrinkingEdge.gap2_true
alias gap3_true := ShrinkingEdge.gap3_true
alias gap2_wrong := ShrinkingEdge.gap2_wrong
alias gap3_wrong := ShrinkingEdge.gap3_wrong
alias corr_abs_le_one := ShrinkingEdge.corr_abs_le_one
alias corr_lipschitz := ShrinkingEdge.corr_lipschitz
alias gap2_lipschitz := ShrinkingEdge.gap2_lipschitz
alias gap3_lipschitz := ShrinkingEdge.gap3_lipschitz
alias wrong_quartet_separation := ShrinkingEdge.wrong_quartet_separation
alias ml_quartet_exists := ShrinkingEdge.ml_quartet_exists
alias quartet_risk_bound := ShrinkingEdge.quartet_risk_bound
alias wrong_maximum_implies_bad := ShrinkingEdge.wrong_maximum_implies_bad
alias ml_wrong_probability_le_risk := ShrinkingEdge.ml_wrong_probability_le_risk
alias ml_topology_risk_bound := ShrinkingEdge.ml_topology_risk_bound
alias shrinking_signal_consistency := ShrinkingEdge.shrinking_signal_consistency
alias root_n_edge_consistency := ShrinkingEdge.root_n_edge_consistency
alias exp_edge_comparison := ShrinkingEdge.exp_edge_comparison
alias length_scale_to_fidelity := ShrinkingEdge.length_scale_to_fidelity
alias ml_success_tends_one := ShrinkingEdge.ml_success_tends_one
alias shrinking_length_ml_consistency := ShrinkingEdge.shrinking_length_ml_consistency
alias gmLaw_isLaw := ShrinkingEdge.gmLaw_isLaw
alias gmLaw_pos := ShrinkingEdge.gmLaw_pos
alias gm_pair_matrices := ShrinkingEdge.gm_pair_matrices
alias gm_pair_determinants := ShrinkingEdge.gm_pair_determinants
alias gm_true_gaps := ShrinkingEdge.gm_true_gaps
alias gm_wrong_gaps := ShrinkingEdge.gm_wrong_gaps
alias stationary_determinant_signal := ShrinkingEdge.stationary_determinant_signal
alias determinant_lipschitz := ShrinkingEdge.determinant_lipschitz
alias detPair_bound := ShrinkingEdge.detPair_bound
alias detPair_lipschitz := ShrinkingEdge.detPair_lipschitz
alias determinant_gap_lipschitz := ShrinkingEdge.determinant_gap_lipschitz
alias wrong_gm_separation := ShrinkingEdge.wrong_gm_separation
alias general_markov_quartet_risk := ShrinkingEdge.general_markov_quartet_risk
alias general_markov_signal_consistency := ShrinkingEdge.general_markov_signal_consistency
alias stationary_shrinking_gm_consistency := ShrinkingEdge.stationary_shrinking_gm_consistency
alias quartetMarginal_isLaw := ShrinkingEdge.quartetMarginal_isLaw
alias quartetMarginal_l1 := ShrinkingEdge.quartetMarginal_l1
alias quartet_witness_risk := ShrinkingEdge.quartet_witness_risk
alias quartet_witness_consistency := ShrinkingEdge.quartet_witness_consistency
alias chosen_wrong_probability_le_badFit := ShrinkingEdge.chosen_wrong_probability_le_badFit

end
end ShrinkingEdgeChallenge
