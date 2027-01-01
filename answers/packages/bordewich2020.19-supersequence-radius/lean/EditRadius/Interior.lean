module

public import EditRadius.Mobile

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem deep_step {W X : Word} {A K : Finset ℕ} {r i : ℕ}
    {l m s : List Event} {u v : Event}
    (h : Tiling W X A K r l i (m++s)) (hw : inside A W)
    (block : RunOf Event.pos (3*H r) u v m) (gap : ∀ e ∈ s, v.pos+6*H r < e.pos)
    (deep : ∀ e ∈ m, ¬boundaryHit W r e) :
    ∃ k, TileStep W X A K r l i m s k := by
  sorry

end EditRadius
