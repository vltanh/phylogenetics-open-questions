module

public import NNISPRGap.Model
public import NNISPRGap.Core

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

private theorem row_for_cherries :
    ∀ a b c d : Leaf, a ≠ b → c ≠ d → Disjoint ({a, b} : Cherry) {c, d} →
      ∃ x : Row, shape x = {{a, b}, {c, d}} := by
  decide

theorem shape_valid (x : Row) : validCore (shape x) := by
  revert x
  unfold validCore
  decide

theorem shape_injective : Function.Injective shape := by
  have h : ∀ x y : Row, shape x = shape y → x = y := by decide
  exact fun {x y} => h x y

theorem listed (T : Core) (h : validCore T) : shape (indexTree T) = T := by
  obtain ⟨C, D, hCD, hT⟩ := card_eq_two.mp h.1
  subst T
  have hC : C ∈ ({C, D} : Core) := by simp
  have hD : D ∈ ({C, D} : Core) := by simp
  have hd := h.2.2 C hC D hD hCD
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h.2.1 C hC)
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp (h.2.1 D hD)
  have hrow := row_for_cherries a b c d hab hcd hd
  rw [indexTree, dite_eq_left hrow]
  exact hrow.choose_spec

theorem row_index (x : Row) : indexTree (shape x) = x := by
  exact shape_injective (listed (shape x) (shape_valid x))

theorem extremes : indexTree trap = 9 ∧ indexTree mode = 7 := by
  have h : shape 9 = trap ∧ shape 7 = mode := by decide
  rw [← h.1, ← h.2]
  exact ⟨row_index 9, row_index 7⟩

end NNISPRGap
