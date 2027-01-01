module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem scs_cap (F : List Word) (L : ℕ) (h : ∀ v ∈ F, v.length ≤ L) :
    (∃ y : Word, y.length ≤ L ∧ ∀ v ∈ F, v.Sublist y) ↔
      ∃ y : Word, y.length = L ∧ ∀ v ∈ F, lev v y ≤ L-v.length := by
  sorry

theorem lcs_cap (F : List Word) (L : ℕ) (h : ∀ v ∈ F, L ≤ v.length) :
    (∃ y : Word, L ≤ y.length ∧ ∀ v ∈ F, y.Sublist v) ↔
      ∃ y : Word, y.length = L ∧ ∀ v ∈ F, lev v y ≤ v.length-L := by
  sorry

end EditRadius
