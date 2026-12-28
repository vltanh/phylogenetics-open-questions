module

public import WidthExtrema.Threshold
public import WidthExtrema.Minimum
public import WidthExtrema.Relabelling

public noncomputable section
namespace WidthExtremaChallenge
open WidthExtrema
open scoped BigOperators

alias levelNodes_node_succ := WidthExtrema.levelNodes_node_succ
alias width_node_succ := WidthExtrema.width_node_succ
alias levelNodes_sizeOf := WidthExtrema.levelNodes_sizeOf
alias width_eq_zero_of_sizeOf_lt := WidthExtrema.width_eq_zero_of_sizeOf_lt
alias code_ne_zero := WidthExtrema.code_ne_zero
alias code_exponent := WidthExtrema.code_exponent
alias width_eq_zero_of_code_le := WidthExtrema.width_eq_zero_of_code_le
alias decode_profile := WidthExtrema.decode_profile
alias shift_exponent_zero := WidthExtrema.shift_exponent_zero
alias shift_exponent_succ := WidthExtrema.shift_exponent_succ
alias graft_code := WidthExtrema.graft_code
alias finite_recursion := WidthExtrema.finite_recursion
alias binary_width_succ := WidthExtrema.binary_width_succ
alias binary_signed_jump := WidthExtrema.binary_signed_jump
alias forks_le_width := WidthExtrema.forks_le_width
alias binary_forks_succ_le := WidthExtrema.binary_forks_succ_le
alias binary_forks_le_ancestors := WidthExtrema.binary_forks_le_ancestors
alias binary_leaves_eq_forks := WidthExtrema.binary_leaves_eq_forks
alias ceiling_sum := WidthExtrema.ceiling_sum
alias threshold_eq_ancestors := WidthExtrema.threshold_eq_ancestors
alias ancestors_mono := WidthExtrema.ancestors_mono
alias binary_ancestors_le_forks := WidthExtrema.binary_ancestors_le_forks
alias threshold_le_of_gain := WidthExtrema.threshold_le_of_gain
alias caterpillar_binary := WidthExtrema.caterpillar_binary
alias caterpillar_width := WidthExtrema.caterpillar_width
alias caterpillar_leaves := WidthExtrema.caterpillar_leaves
alias caterpillar_gain := WidthExtrema.caterpillar_gain
alias valid_gain_ge_one := WidthExtrema.valid_gain_ge_one
alias minimum_one := WidthExtrema.minimum_one
alias children_relabelled := WidthExtrema.children_relabelled
alias mapLeaves_relabelled := WidthExtrema.mapLeaves_relabelled
alias eligible_relabelled := WidthExtrema.eligible_relabelled
alias eligible_on_orbit := WidthExtrema.eligible_on_orbit

end WidthExtremaChallenge
