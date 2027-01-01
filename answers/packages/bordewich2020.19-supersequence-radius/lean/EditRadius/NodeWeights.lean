module

public import EditRadius.Powers
public import EditRadius.Independent

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem node_law {q : ℕ} (U A : Fin q → Word) (D E r : ℕ) (hf : fits U A D E r) :
    rule U A D E r (weight U A D E r) ∧
    ∀ c, penalty (gapFee U A E) c ≤ maxFee D E r := by
  sorry

end EditRadius
