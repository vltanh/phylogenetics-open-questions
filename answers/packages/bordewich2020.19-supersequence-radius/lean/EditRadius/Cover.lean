module

public import EditRadius.Interior

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem describe_script {W X : Word} {A K : Finset ℕ} {r i : ℕ} {l s : List Event}
    (h : Tiling W X A K r l i s) (hw : inside A W) :
    ∃ ss xs, describes W X A K r l i s ss xs := by
  sorry

theorem cover_script {W X : Word} {A K : Finset ℕ} {r : ℕ} {s : List Event}
    (hs : legal W.length A 0 s) (hw : inside A W) (size : s.length ≤ r)
    (out : write 0 W s = X) (elig : ∀ e ∈ s, tile W r e ∈ K) :
    ∃ ss ∈ listsOf (slotsOf W r K A) r, ∃ xs, placed W r ∅ 0 ss xs ∧
      inst W 0 ss xs = X ∧ guarded W X A r [] 0 ss xs := by
  sorry

end EditRadius
