module
public import GroupElimination.Principles
import Mathlib.Tactic

public section
namespace GroupElimination

/- The three diagonal entries serve as coordinates on the first eight rows. -/

theorem entry_0_0 (W : Weights) : W.q 0 0 = 1 := by
  exact W.unit

theorem entry_0_1 (W : Weights) : W.q 0 1 = 1/2 := by
  linarith only [W.pascal 0 0, entry_0_0 W, W.symm 1 0]

theorem entry_1_0 (W : Weights) : W.q 1 0 = 1/2 :=
  (W.symm 1 0).trans (entry_0_1 W)

theorem entry_0_2 (W : Weights) : W.q 0 2 = 1/2 - (W.q 1 1) := by
  linarith only [W.pascal 0 1, entry_0_1 W]

theorem entry_2_0 (W : Weights) : W.q 2 0 = 1/2 - (W.q 1 1) :=
  (W.symm 2 0).trans (entry_0_2 W)

theorem entry_1_2 (W : Weights) : W.q 1 2 = (W.q 1 1)/2 := by
  linarith only [W.pascal 1 1, W.symm 2 1]

theorem entry_2_1 (W : Weights) : W.q 2 1 = (W.q 1 1)/2 :=
  (W.symm 2 1).trans (entry_1_2 W)

theorem entry_0_3 (W : Weights) : W.q 0 3 = 1/2 - 3 * (W.q 1 1)/2 := by
  linarith only [W.pascal 0 2, entry_0_2 W, entry_1_2 W]

theorem entry_3_0 (W : Weights) : W.q 3 0 = 1/2 - 3 * (W.q 1 1)/2 :=
  (W.symm 3 0).trans (entry_0_3 W)

theorem entry_1_3 (W : Weights) : W.q 1 3 = (W.q 1 1)/2 - (W.q 2 2) := by
  linarith only [W.pascal 1 2, entry_1_2 W]

theorem entry_3_1 (W : Weights) : W.q 3 1 = (W.q 1 1)/2 - (W.q 2 2) :=
  (W.symm 3 1).trans (entry_1_3 W)

theorem entry_0_4 (W : Weights) : W.q 0 4 = -2 * (W.q 1 1) + (W.q 2 2) + 1/2 := by
  linarith only [W.pascal 0 3, entry_0_3 W, entry_1_3 W]

theorem entry_4_0 (W : Weights) : W.q 4 0 = -2 * (W.q 1 1) + (W.q 2 2) + 1/2 :=
  (W.symm 4 0).trans (entry_0_4 W)

theorem entry_2_3 (W : Weights) : W.q 2 3 = (W.q 2 2)/2 := by
  linarith only [W.pascal 2 2, W.symm 3 2]

theorem entry_3_2 (W : Weights) : W.q 3 2 = (W.q 2 2)/2 :=
  (W.symm 3 2).trans (entry_2_3 W)

theorem entry_1_4 (W : Weights) : W.q 1 4 = (W.q 1 1)/2 - 3 * (W.q 2 2)/2 := by
  linarith only [W.pascal 1 3, entry_1_3 W, entry_2_3 W]

theorem entry_4_1 (W : Weights) : W.q 4 1 = (W.q 1 1)/2 - 3 * (W.q 2 2)/2 :=
  (W.symm 4 1).trans (entry_1_4 W)

theorem entry_0_5 (W : Weights) : W.q 0 5 = -5 * (W.q 1 1)/2 + 5 * (W.q 2 2)/2 + 1/2 := by
  linarith only [W.pascal 0 4, entry_0_4 W, entry_1_4 W]

theorem entry_5_0 (W : Weights) : W.q 5 0 = -5 * (W.q 1 1)/2 + 5 * (W.q 2 2)/2 + 1/2 :=
  (W.symm 5 0).trans (entry_0_5 W)

theorem entry_2_4 (W : Weights) : W.q 2 4 = (W.q 2 2)/2 - (W.q 3 3) := by
  linarith only [W.pascal 2 3, entry_2_3 W]

theorem entry_4_2 (W : Weights) : W.q 4 2 = (W.q 2 2)/2 - (W.q 3 3) :=
  (W.symm 4 2).trans (entry_2_4 W)

theorem entry_1_5 (W : Weights) : W.q 1 5 = (W.q 1 1)/2 - 2 * (W.q 2 2) + (W.q 3 3) := by
  linarith only [W.pascal 1 4, entry_1_4 W, entry_2_4 W]

theorem entry_5_1 (W : Weights) : W.q 5 1 = (W.q 1 1)/2 - 2 * (W.q 2 2) + (W.q 3 3) :=
  (W.symm 5 1).trans (entry_1_5 W)

theorem entry_0_6 (W : Weights) : W.q 0 6 = -3 * (W.q 1 1) + 9 * (W.q 2 2)/2 - (W.q 3 3) + 1/2 := by
  linarith only [W.pascal 0 5, entry_0_5 W, entry_1_5 W]

theorem entry_6_0 (W : Weights) : W.q 6 0 = -3 * (W.q 1 1) + 9 * (W.q 2 2)/2 - (W.q 3 3) + 1/2 :=
  (W.symm 6 0).trans (entry_0_6 W)

theorem scale_2 (W : Weights) : scale W 0 = 1 := by
  rfl

theorem scale_3 (W : Weights) : scale W 1 = 3/2 := by
  rw [scale, scale_2, entry_0_1]

  ring

theorem scale_4 (W : Weights) : scale W 2 = 2 - (W.q 1 1) := by
  rw [scale, scale_3, entry_0_2]

  ring

theorem scale_5 (W : Weights) : scale W 3 = 5/2 - 5 * (W.q 1 1)/2 := by
  rw [scale, scale_4, entry_0_3]

  ring

theorem scale_6 (W : Weights) : scale W 4 = -9 * (W.q 1 1)/2 + (W.q 2 2) + 3 := by
  rw [scale, scale_5, entry_0_4]

  ring

theorem scale_7 (W : Weights) : scale W 5 = -7 * (W.q 1 1) + 7 * (W.q 2 2)/2 + 7/2 := by
  rw [scale, scale_6, entry_0_5]

  ring

theorem scale_8 (W : Weights) : scale W 6 = -10 * (W.q 1 1) + 8 * (W.q 2 2) - (W.q 3 3) + 4 := by
  rw [scale, scale_7, entry_0_6]

  ring

theorem moment_bounds (W : Weights) : 0 ≤ W.q 1 1 ∧ W.q 1 1 ≤ 1/3 := by
  constructor
  · exact W.nonneg _ _
  · linarith only [entry_0_3 W, W.nonneg 0 3]

end GroupElimination
