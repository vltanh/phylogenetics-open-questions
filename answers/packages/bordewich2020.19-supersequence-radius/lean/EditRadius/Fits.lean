module

public import EditRadius.Index
public import EditRadius.Slices

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem node_fits {I : Type} {W : Word} {r : ℕ} {z : I → List Event} {ss : List Slot}
    {J : Finset Start} {xs : List ℕ} {K A : Finset ℕ}
    (mem : ss ∈ listsOf (slotsOf W r K A) r) (h : placed W r J 0 ss xs) :
    let N := nodeFor W r z ss J
    fits N.U N.A (D r) (exponentLimit r) r := by
  sorry

end EditRadius
