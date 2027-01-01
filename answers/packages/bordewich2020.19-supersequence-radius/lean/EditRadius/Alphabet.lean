module

public import EditRadius.Space

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem inst_inside {W : Word} {r : ℕ} {K A : Finset ℕ} {ss : List Slot} (i : ℕ)
    (xs : List ℕ) (hw : inside A W) (mem : ss ∈ listsOf (slotsOf W r K A) r) :
    inside A (inst W i ss xs) := by
  sorry

theorem candidates_inside {I : Type} [Fintype I] {W : Word} {T : I → Word} {A : Finset ℕ}
    {r : ℕ} {X : Word} (hw : inside A W) (mem : X ∈ medCandidates W T A r) :
    inside A X := by
  sorry

end EditRadius
