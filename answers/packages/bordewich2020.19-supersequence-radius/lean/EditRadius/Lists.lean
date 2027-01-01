module

public import EditRadius.Explore

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem listsOf_mem {α : Type} [DecidableEq α] {B : Finset α} {x : List α} {d : ℕ} :
    x ∈ listsOf B d ↔ x.length ≤ d ∧ ∀ a ∈ x, a ∈ B := by
  sorry

theorem listsOf_size {α : Type} [DecidableEq α] (B : Finset α) (d : ℕ) :
    (listsOf B d).card ≤ (B.card+1)^d := by
  sorry

theorem mem_slot {W : Word} {r : ℕ} {K A : Finset ℕ} {s : Slot} :
    s ∈ slotsOf W r K A ↔ (s.mobile,s.address) ∈ labels W r K ∧
    s.width ≤ slotLimit r ∧ s.value.length ≤ slotLimit r ∧ inside A s.value := by
  sorry

end EditRadius
