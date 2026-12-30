module
public import FastMulRFSCritical.Rival

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFSCritical

theorem true_count_checked_row0 : branchTrueCount branch0 = 0 := by decide +kernel

theorem true_count_checked_row1 : branchTrueCount branch1 = 0 := by decide +kernel

theorem true_count_checked_row2 : branchTrueCount branch2 = 0 := by decide +kernel

theorem true_count_checked_row3 : branchTrueCount branch3 = 0 := by decide +kernel

theorem true_count_checked_row4 : branchTrueCount branch4 = 0 := by decide +kernel

theorem true_count_checked_row5 : branchTrueCount branch5 = 0 := by decide +kernel

theorem true_count_checked_row6 : branchTrueCount branch6 = 0 := by decide +kernel

theorem true_count_checked_row7 : branchTrueCount branch7 = 0 := by decide +kernel

theorem true_count_checked_row8 : branchTrueCount branch8 = 0 := by decide +kernel

theorem true_count_checked_row9 : branchTrueCount branch9 = 0 := by decide +kernel

theorem true_count_checked_row10 : branchTrueCount branch10 = 0 := by decide +kernel

theorem true_count_checked_row11 : branchTrueCount branch11 = 0 := by decide +kernel

theorem true_count_checked_row12 : branchTrueCount branch12 = 0 := by decide +kernel

theorem true_count_checked_row13 : branchTrueCount branch13 = 0 := by decide +kernel

theorem true_count_checked_row14 : branchTrueCount branch14 = 1 := by decide +kernel

theorem true_count_checked : trueCount = 1 := by
  rw [trueCount_branches]
  norm_num only [true_count_checked_row0, true_count_checked_row1, true_count_checked_row2, true_count_checked_row3, true_count_checked_row4, true_count_checked_row5, true_count_checked_row6, true_count_checked_row7, true_count_checked_row8, true_count_checked_row9, true_count_checked_row10, true_count_checked_row11, true_count_checked_row12, true_count_checked_row13, true_count_checked_row14]

end FastMulRFSCritical
