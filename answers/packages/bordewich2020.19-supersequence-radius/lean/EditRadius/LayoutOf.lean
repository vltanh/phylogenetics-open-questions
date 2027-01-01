module

public import EditRadius.Index
public import EditRadius.Draw

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem layout_of {W : Word} {r q i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    {U A : Fin q → Word} (d : Descriptors W r J ss U A) (h : placed W r J i ss xs) :
    Layout U A (initial q ss.length) (inst W i ss xs)
      (fun c => draw W r J (extendCounts c) i ss xs) := by
  sorry

theorem node_layout {I : Type} {W : Word} {r : ℕ} {z : I → List Event} {ss : List Slot}
    {J : Finset Start} {xs : List ℕ} (h : placed W r J 0 ss xs) :
    let N := nodeFor W r z ss J
    Layout N.U N.A univ (inst W 0 ss xs) N.Z ∧ Layout N.U N.A univ N.Y N.Z := by
  sorry

end EditRadius
