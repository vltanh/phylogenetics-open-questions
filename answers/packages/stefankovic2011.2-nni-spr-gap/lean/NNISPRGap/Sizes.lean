module

public import NNISPRGap.Table

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem degree_five : boundary5.card = 4 ∧ 9 ∉ boundary5 := by
  decide

theorem delete_size (i : Leaf) (x : Row) : (deleteBlock i x).card = 5 := by
  revert i x
  decide

theorem pair_size (c : Cherry) (h : (pairBlock c).Nonempty) : (pairBlock c).card = 3 := by
  obtain ⟨x, hx⟩ := h
  have hpairs : ∀ y : Row, ∀ a ∈ shape y, (pairBlock a).card = 3 := by decide
  exact hpairs x c (Finset.mem_filter.mp hx).2

end NNISPRGap
