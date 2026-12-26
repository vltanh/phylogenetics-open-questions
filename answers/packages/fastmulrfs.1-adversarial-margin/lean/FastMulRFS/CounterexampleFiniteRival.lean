module
public import FastMulRFS.CounterexampleFiniteCladeThree

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFS.Counterexample

theorem rival_count_checked_row0 : branchRivalCount branch0 = 0 := by decide +kernel

theorem rival_count_checked_row1 : branchRivalCount branch1 = 0 := by decide +kernel

theorem rival_count_checked_row2 : branchRivalCount branch2 = 0 := by decide +kernel

theorem rival_count_checked_row3 : branchRivalCount branch3 = 0 := by decide +kernel

theorem rival_count_checked_row4 : branchRivalCount branch4 = 0 := by decide +kernel

theorem rival_count_checked_row5 : branchRivalCount branch5 = 0 := by decide +kernel

theorem rival_count_checked_row6 : branchRivalCount branch6 = 0 := by decide +kernel

theorem rival_count_checked_row7 : branchRivalCount branch7 = 0 := by decide +kernel

theorem rival_count_checked_row8 : branchRivalCount branch8 = 0 := by decide +kernel

theorem rival_count_checked_row9 : branchRivalCount branch9 = 1 := by decide +kernel

theorem rival_count_checked_row10 : branchRivalCount branch10 = 0 := by decide +kernel

theorem rival_count_checked_row11 : branchRivalCount branch11 = 0 := by decide +kernel

theorem rival_count_checked_row12 : branchRivalCount branch12 = 0 := by decide +kernel

theorem rival_count_checked_row13 : branchRivalCount branch13 = 0 := by decide +kernel

theorem rival_count_checked_row14 : branchRivalCount branch14 = 1 := by decide +kernel

/-- Original finite count, assembled from exact bounded first-merger rows. -/
theorem rival_count_checked : rivalCount = 2 := by
  rw [rivalCount_branches]
  norm_num only [rival_count_checked_row0, rival_count_checked_row1, rival_count_checked_row2, rival_count_checked_row3, rival_count_checked_row4, rival_count_checked_row5, rival_count_checked_row6, rival_count_checked_row7, rival_count_checked_row8, rival_count_checked_row9, rival_count_checked_row10, rival_count_checked_row11, rival_count_checked_row12, rival_count_checked_row13, rival_count_checked_row14]

end FastMulRFS.Counterexample
