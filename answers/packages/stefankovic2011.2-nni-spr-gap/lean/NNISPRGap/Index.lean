module

public import NNISPRGap.Table
public import NNISPRGap.Core

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem shape_valid (x : Row) : validCore (shape x) := by
  sorry

theorem shape_injective : Function.Injective shape := by
  sorry

theorem listed (T : Core) (h : validCore T) : shape (indexTree T) = T := by
  sorry

theorem row_index (x : Row) : indexTree (shape x) = x := by
  sorry

theorem extremes : indexTree trap = 9 ∧ indexTree mode = 7 := by
  sorry


end NNISPRGap
