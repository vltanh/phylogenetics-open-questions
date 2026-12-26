module
public import FastMulRFS.CounterexampleFiniteSplitThree

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFS.Counterexample

theorem clade_two_checked_row0 : branchCount branch0 cladeTwo true = 30 := by decide +kernel

theorem clade_two_checked_row1 : branchCount branch1 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row2 : branchCount branch2 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row3 : branchCount branch3 cladeTwo true = 30 := by decide +kernel

theorem clade_two_checked_row4 : branchCount branch4 cladeTwo true = 30 := by decide +kernel

theorem clade_two_checked_row5 : branchCount branch5 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row6 : branchCount branch6 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row7 : branchCount branch7 cladeTwo true = 30 := by decide +kernel

theorem clade_two_checked_row8 : branchCount branch8 cladeTwo true = 30 := by decide +kernel

theorem clade_two_checked_row9 : branchCount branch9 cladeTwo true = 180 := by decide +kernel

theorem clade_two_checked_row10 : branchCount branch10 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row11 : branchCount branch11 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row12 : branchCount branch12 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row13 : branchCount branch13 cladeTwo true = 0 := by decide +kernel

theorem clade_two_checked_row14 : branchCount branch14 cladeTwo true = 30 := by decide +kernel

/-- Original finite count, assembled from exact bounded first-merger rows. -/
theorem clade_two_checked : sixCount cladeTwo true = 360 := by
  rw [sixCount_branches]
  norm_num only [clade_two_checked_row0, clade_two_checked_row1, clade_two_checked_row2, clade_two_checked_row3, clade_two_checked_row4, clade_two_checked_row5, clade_two_checked_row6, clade_two_checked_row7, clade_two_checked_row8, clade_two_checked_row9, clade_two_checked_row10, clade_two_checked_row11, clade_two_checked_row12, clade_two_checked_row13, clade_two_checked_row14]

end FastMulRFS.Counterexample
