module
public import FastMulRFS.CounterexampleFiniteCladeTwo

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFS.Counterexample

theorem clade_three_checked_row0 : branchCount branch0 cladeThree true = 15 := by decide +kernel

theorem clade_three_checked_row1 : branchCount branch1 cladeThree true = 15 := by decide +kernel

theorem clade_three_checked_row2 : branchCount branch2 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row3 : branchCount branch3 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row4 : branchCount branch4 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row5 : branchCount branch5 cladeThree true = 15 := by decide +kernel

theorem clade_three_checked_row6 : branchCount branch6 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row7 : branchCount branch7 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row8 : branchCount branch8 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row9 : branchCount branch9 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row10 : branchCount branch10 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row11 : branchCount branch11 cladeThree true = 0 := by decide +kernel

theorem clade_three_checked_row12 : branchCount branch12 cladeThree true = 30 := by decide +kernel

theorem clade_three_checked_row13 : branchCount branch13 cladeThree true = 30 := by decide +kernel

theorem clade_three_checked_row14 : branchCount branch14 cladeThree true = 30 := by decide +kernel

/-- Original finite count, assembled from exact bounded first-merger rows. -/
theorem clade_three_checked : sixCount cladeThree true = 135 := by
  rw [sixCount_branches]
  norm_num only [clade_three_checked_row0, clade_three_checked_row1, clade_three_checked_row2, clade_three_checked_row3, clade_three_checked_row4, clade_three_checked_row5, clade_three_checked_row6, clade_three_checked_row7, clade_three_checked_row8, clade_three_checked_row9, clade_three_checked_row10, clade_three_checked_row11, clade_three_checked_row12, clade_three_checked_row13, clade_three_checked_row14]

end FastMulRFS.Counterexample
