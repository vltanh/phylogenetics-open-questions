module

public import NNISPRGap.Table

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem degree_five : boundary5.card = 4 ∧ 9 ∉ boundary5 := by
  sorry

theorem delete_size (i : Leaf) (x : Row) : (deleteBlock i x).card = 5 := by
  sorry

theorem pair_size (c : Cherry) (h : (pairBlock c).Nonempty) : (pairBlock c).card = 3 := by
  sorry


end NNISPRGap
