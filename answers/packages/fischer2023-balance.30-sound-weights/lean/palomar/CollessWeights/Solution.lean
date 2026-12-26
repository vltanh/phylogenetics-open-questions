module

public import CollessWeights.Results
public import CollessWeights.Algebraic

public noncomputable section
namespace CollessWeightsChallenge
open CollessWeights
open Polynomial
open scoped BigOperators

alias profile_nil := CollessWeights.profile_nil
alias profile_cons := CollessWeights.profile_cons
alias profile_zero_of_not_mem := CollessWeights.profile_zero_of_not_mem
alias profile_append := CollessWeights.profile_append
alias profile_lt_product := CollessWeights.profile_lt_product
alias last_degree_dominates := CollessWeights.last_degree_dominates
alias degree_conservation := CollessWeights.degree_conservation
alias adjusted_size := CollessWeights.adjusted_size
alias prod_eq_of_profiles := CollessWeights.prod_eq_of_profiles
alias recover_profile := CollessWeights.recover_profile
alias regular_valid := CollessWeights.regular_valid
alias regular_symmetric := CollessWeights.regular_symmetric
alias regular_iso_injective := CollessWeights.regular_iso_injective
alias regular_leaves := CollessWeights.regular_leaves
alias iso_fsize := CollessWeights.iso_fsize
alias symmetric_word := CollessWeights.symmetric_word
alias index_nonneg := CollessWeights.index_nonneg
alias symmetric_index_zero := CollessWeights.symmetric_index_zero
alias hyperplane_criterion := CollessWeights.hyperplane_criterion
alias primeAt_prime := CollessWeights.primeAt_prime
alias primeAt_le_power := CollessWeights.primeAt_le_power
alias prime_weight_nonneg := CollessWeights.prime_weight_nonneg
alias prime_growth := CollessWeights.prime_growth
alias code_is_size := CollessWeights.code_is_size
alias code_bound := CollessWeights.code_bound
alias prime_gap := CollessWeights.prime_gap
alias tower_power := CollessWeights.tower_power
alias tower_bounds := CollessWeights.tower_bounds
alias tower_growth := CollessWeights.tower_growth
alias prime_binomial_irreducible := CollessWeights.prime_binomial_irreducible
alias tower_rebase := CollessWeights.tower_rebase
alias profile_size_with_leaves := CollessWeights.profile_size_with_leaves
alias tower_sound := CollessWeights.tower_sound
alias regular_code_valuation := CollessWeights.regular_code_valuation
alias prime_sound := CollessWeights.prime_sound
alias prime_comb_from_growth := CollessWeights.prime_comb_from_growth
alias tower_comb_from_growth := CollessWeights.tower_comb_from_growth
alias colliding_words_unsound := CollessWeights.colliding_words_unsound

end CollessWeightsChallenge
