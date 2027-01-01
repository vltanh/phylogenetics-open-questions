module

public import EditRadius.Binary

@[expose] public noncomputable section

namespace EditRadius

open Finset

def hasBit (r a : ℕ) (X : Word) := ∃ j, a+r ≤ j ∧ j ≤ a+3*r ∧ X[j]? = some 1

theorem hasBit_iff {r a u : ℕ} {X : Word} {b : Bool} (left : a ≤ u+r)
    (right : u ≤ a+r) (copy : sl X u (u+(4*r+1)) = panel r b) :
    hasBit r a X ↔ b = true := by
  constructor
  · rintro ⟨j,low,high,hit⟩
    have bit : (panel r b)[j-u]? = some 1 := by
      rw [← copy, sl_at (by omega), Nat.add_sub_of_le (by omega)]
      exact hit
    have mem := List.mem_of_getElem? bit
    cases b <;> simp [panel, List.mem_replicate] at mem ⊢
  · rintro rfl
    refine ⟨u+2*r, by omega, by omega, ?_⟩
    rw [← sl_at (j:=u+(4*r+1)) (by omega), copy, panel, List.append_assoc,
      List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    rfl

end EditRadius
