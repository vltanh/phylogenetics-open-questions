module
public import FastMulRFS.CounterexampleFiniteSplitTwo

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFS.Counterexample

theorem split_three_checked_row0 : branchCount branch0 splitThree false = 36 := by decide +kernel

theorem split_three_checked_row1 : branchCount branch1 splitThree false = 36 := by decide +kernel

theorem split_three_checked_row2 : branchCount branch2 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row3 : branchCount branch3 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row4 : branchCount branch4 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row5 : branchCount branch5 splitThree false = 36 := by decide +kernel

theorem split_three_checked_row6 : branchCount branch6 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row7 : branchCount branch7 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row8 : branchCount branch8 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row9 : branchCount branch9 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row10 : branchCount branch10 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row11 : branchCount branch11 splitThree false = 0 := by decide +kernel

theorem split_three_checked_row12 : branchCount branch12 splitThree false = 36 := by decide +kernel

theorem split_three_checked_row13 : branchCount branch13 splitThree false = 36 := by decide +kernel

theorem split_three_checked_row14 : branchCount branch14 splitThree false = 36 := by decide +kernel

/-- Original finite count, assembled from exact bounded first-merger rows. -/
theorem split_three_checked : sixCount splitThree false = 216 := by
  rw [sixCount_branches]
  norm_num only [split_three_checked_row0, split_three_checked_row1, split_three_checked_row2, split_three_checked_row3, split_three_checked_row4, split_three_checked_row5, split_three_checked_row6, split_three_checked_row7, split_three_checked_row8, split_three_checked_row9, split_three_checked_row10, split_three_checked_row11, split_three_checked_row12, split_three_checked_row13, split_three_checked_row14]

end FastMulRFS.Counterexample
