module

public import EditRadius.Oppose
public import EditRadius.BitCost

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem binary_obstruction (r t : ℕ) :
    let I := (Fin (r+1) → Bool) × Fin (t+1)
    Fintype.card I = (t+1)*2^(r+1) ∧
    ∃ T : I → Word, (∀ i, inside {0,1} (T i) ∧ (T i).length = (r+1)*(4*r+1)) ∧
      (∀ X, t < (violations T (fun _ => r) X univ).card) ∧
      ∀ S : Finset I, S ⊂ univ → ∃ X, inside {0,1} X ∧ X.length = (r+1)*(4*r+1) ∧
        (violations T (fun _ => r) X S).card ≤ t := by
  sorry

end EditRadius
