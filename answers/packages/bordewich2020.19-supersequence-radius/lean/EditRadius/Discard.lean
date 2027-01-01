module

public import EditRadius.Strings

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem choice_count (k : ℕ) (V : Finset ℕ) (G : Edges) (f : ℕ → ℕ)
    (hf : assignment (k+1) V f) :
    ballCount (k+1) (k+1) (choiceText f) (instanceRows k V G) =
      (k+1)*multiplicity (k+1) (edgeList k V G) + earned (edgeList k V G) f := by
  sorry

theorem discard_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k)
    (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, enoughRows k V G ≤ ballCount l (k+1) x (instanceRows k V G) := by
  sorry

end EditRadius
