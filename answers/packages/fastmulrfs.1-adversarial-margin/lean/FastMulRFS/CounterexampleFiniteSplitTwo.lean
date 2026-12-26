module
public import FastMulRFS.CounterexampleFiniteLength

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFS.Counterexample

theorem split_two_checked_row0 : branchCount branch0 splitTwo false = 36 := by decide +kernel

theorem split_two_checked_row1 : branchCount branch1 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row2 : branchCount branch2 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row3 : branchCount branch3 splitTwo false = 36 := by decide +kernel

theorem split_two_checked_row4 : branchCount branch4 splitTwo false = 36 := by decide +kernel

theorem split_two_checked_row5 : branchCount branch5 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row6 : branchCount branch6 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row7 : branchCount branch7 splitTwo false = 36 := by decide +kernel

theorem split_two_checked_row8 : branchCount branch8 splitTwo false = 36 := by decide +kernel

theorem split_two_checked_row9 : branchCount branch9 splitTwo false = 180 := by decide +kernel

theorem split_two_checked_row10 : branchCount branch10 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row11 : branchCount branch11 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row12 : branchCount branch12 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row13 : branchCount branch13 splitTwo false = 0 := by decide +kernel

theorem split_two_checked_row14 : branchCount branch14 splitTwo false = 36 := by decide +kernel

/-- Original finite count, assembled from exact bounded first-merger rows. -/
theorem split_two_checked : sixCount splitTwo false = 396 := by
  rw [sixCount_branches]
  norm_num only [split_two_checked_row0, split_two_checked_row1, split_two_checked_row2, split_two_checked_row3, split_two_checked_row4, split_two_checked_row5, split_two_checked_row6, split_two_checked_row7, split_two_checked_row8, split_two_checked_row9, split_two_checked_row10, split_two_checked_row11, split_two_checked_row12, split_two_checked_row13, split_two_checked_row14]

end FastMulRFS.Counterexample
