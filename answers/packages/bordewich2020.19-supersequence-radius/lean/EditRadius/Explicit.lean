module

public import EditRadius.Atoms

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem fixed_prepend {W X : Word} {A K : Finset ℕ} {r i k : ℕ}
    {l m s : List Event} {ss : List Slot} {xs : List ℕ}
    (ik : i ≤ k) (kw : k ≤ W.length)
    (hl : legal i A 0 l) (hm : legal k A i m) (hs : legal W.length A k s)
    (labelsOK : ∀ e ∈ m, (false,e.pos) ∈ labels W r K)
    (h : describes W X A K r (l++m) k s ss xs) :
    ∃ vs ys, describes W X A K r l i (m++s) vs ys := by
  sorry

end EditRadius
