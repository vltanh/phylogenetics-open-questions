module

public import EQSCherry.Main
public import EQSCherry.Solution

-- Prepared runtime audit; deliberately not executed in this draft session.
#print axioms EQSCherryChallenge.goodCount_zero
#print axioms EQSCherryChallenge.leaf_tripod
#print axioms EQSCherryChallenge.common_tripod_cherry
#print axioms EQSCherryChallenge.witness_separates
#print axioms EQSCherryChallenge.displayed_not_separated
#print axioms EQSCherryChallenge.zeroGood_iff_cherry
#print axioms EQSCherryChallenge.cherry_exists
#print axioms EQSCherryChallenge.quotient_system
#print axioms EQSCherryChallenge.quotient_displayed
#print axioms EQSCherryChallenge.lift_tripod
#print axioms EQSCherryChallenge.quotient_pathCover
#print axioms EQSCherryChallenge.expand_quotient
#print axioms EQSCherryChallenge.three_taxon_sides
#print axioms EQSCherryChallenge.decoder_correct
#print axioms EQSCherryChallenge.decoder_exists
#print axioms EQSCherryChallenge.reconstruct_pathCover
#print axioms EQSCherryChallenge.zero_certificate_pair_bound
#print axioms EQSCherryChallenge.cherry_count_bound
#print axioms EQSCherryChallenge.pathCover_record_bound
#print axioms EQSCherryChallenge.quadratic_record_bound
#print axioms EQSCherryChallenge.pathCover_quadratic_bound
#print axioms EQSCherryChallenge.doubling_charge_bound
#print axioms EQSCherryChallenge.amortized_move_bound

-- Weighted exact-recovery extension (source-reviewed; runtime audit pending).
#print axioms EQSCherryChallenge.weightedCover_quotient
#print axioms EQSCherryChallenge.weightedPollution_quotient
#print axioms EQSCherryChallenge.weightedMargin_quotient
#print axioms EQSCherryChallenge.weightedGood_cherry_le
#print axioms EQSCherryChallenge.weightedGood_noncherry_ge
#print axioms EQSCherryChallenge.minimumGood_cherry
#print axioms EQSCherryChallenge.weighted_decoder_correct
#print axioms EQSCherryChallenge.weighted_decoder_exists
#print axioms EQSCherryChallenge.weighted_reconstruct
#print axioms EQSCherryChallenge.contamination_margin
#print axioms EQSCherryChallenge.weighted_reconstruct_contaminated
#print axioms EQSCherryChallenge.weightedCover_delete
#print axioms EQSCherryChallenge.weighted_reconstruct_corrupted
#print axioms EQSCherryChallenge.fourTaxon_binary
#print axioms EQSCherryChallenge.fourTaxon_equal_margin
#print axioms EQSCherryChallenge.fourTaxon_false_minimum
#print axioms EQSCherryChallenge.fourTaxon_wrong_run

-- Guarded QMC closure of the EQS alternative.
#print axioms EQSCherryChallenge.qmc_pair_projection
#print axioms EQSCherryChallenge.qmc_pair_left_empty
#print axioms EQSCherryChallenge.qmc_pair_graft
#print axioms EQSCherryChallenge.guarded_qmc_correct
#print axioms EQSCherryChallenge.guarded_qmc_exists
