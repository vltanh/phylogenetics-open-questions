module

public import WidthIncrease.Main
public import WidthIncrease.SignWord

public noncomputable section
namespace WidthIncreaseChallenge
open WidthIncrease
open scoped BigOperators

alias Tree.size_pos := WidthIncrease.Tree.size_pos
alias Tree.height_pos := WidthIncrease.Tree.height_pos
alias Tree.level_le_size := WidthIncrease.Tree.level_le_size
alias Tree.width_le_size := WidthIncrease.Tree.width_le_size
alias Tree.level_even := WidthIncrease.Tree.level_even
alias Tree.level_succ_le := WidthIncrease.Tree.level_succ_le
alias signed_gain := WidthIncrease.signed_gain
alias support := WidthIncrease.support
alias width_le_height_gain := WidthIncrease.width_le_height_gain
alias Tree.signs_length := WidthIncrease.Tree.signs_length
alias Tree.signs_sum := WidthIncrease.Tree.signs_sum
alias Tree.signs_is_block := WidthIncrease.Tree.signs_is_block
alias tree_bounds := WidthIncrease.tree_bounds
alias size_of_mem_allTrees := WidthIncrease.size_of_mem_allTrees
alias Tree.mem_allTrees := WidthIncrease.Tree.mem_allTrees
alias cap_step := WidthIncrease.cap_step
alias raw_eq_average := WidthIncrease.raw_eq_average
alias moments := WidthIncrease.moments
alias total_split := WidthIncrease.total_split
alias model_counts := WidthIncrease.model_counts
alias four_leaf_caps := WidthIncrease.four_leaf_caps
alias four_leaves := WidthIncrease.four_leaves
alias uniform_transfer_four := WidthIncrease.uniform_transfer_four
alias frontier_fails_over_cap := WidthIncrease.frontier_fails_over_cap

end WidthIncreaseChallenge
