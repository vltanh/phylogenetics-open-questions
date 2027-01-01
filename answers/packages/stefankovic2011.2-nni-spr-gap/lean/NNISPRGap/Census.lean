module

public import NNISPRGap.FiveCuts

@[expose] public noncomputable section

namespace NNISPRGap

theorem cut_values (x : Row) (i : Split) : cut5 x i = 1 ∨ cut5 x i = 2 := by
  unfold cut5
  split <;> simp

theorem score_cut (x : Row) :
    ∑ i : Split, cut5 x i * halfUnits i = 10 + coreScore (shape x) := by
  revert x
  decide

theorem absent_pair (x : Row) (i : Split) (h : cut5 x i = 2) :
    (cherryTips i).1 ≠ (cherryTips i).2 ∧
      ∀ j, signal i j = xor (columns x (cherryTips i).1 j) (columns x (cherryTips i).2 j) := by
  revert x i
  decide

end NNISPRGap
