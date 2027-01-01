module

public import EditRadius.Assemble
public import EditRadius.LayoutOf

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem split_complete {I : Type} {n r : ℕ} {J : Finset Start}
    {W X T : Word} {ss : List Slot} {xs : List ℕ} (t : Track X T n)
    (z : I → List Event) (hp : placed W r J 0 ss xs)
    (h : X = inst W 0 ss xs) (pieces : witnessed t W r J [] 0 ss xs) :
    let N := nodeFor W r z ss J
    ∃ c, SplitAt N.U N.A c univ X T (N.Z c) n := by
  sorry

end EditRadius
