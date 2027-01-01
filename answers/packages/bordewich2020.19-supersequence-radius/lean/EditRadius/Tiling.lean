module

public import EditRadius.Explicit
public import EditRadius.Margins

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Tiling (W X : Word) (A K : Finset ℕ) (r : ℕ)
    (l : List Event) (i : ℕ) (s : List Event) : Prop where
  iw : i ≤ W.length
  hl : legal i A 0 l
  hs : legal W.length A i s
  elig : ∀ e ∈ s, tile W r e ∈ K
  place : i = 0 ∨ ∀ e ∈ s, i+3*H r < e.pos
  output : X = write 0 W (l++s)
  size : l.length+s.length ≤ r

structure TileStep (W X : Word) (A K : Finset ℕ) (r : ℕ)
    (l : List Event) (i : ℕ) (m s : List Event) (k : ℕ) : Prop where
  tail : Tiling W X A K r (l++m) k s
  join : ∀ ss xs, describes W X A K r (l++m) k s ss xs →
    ∃ vs ys, describes W X A K r l i (m++s) vs ys

theorem fixed_step {W X : Word} {A K : Finset ℕ} {r i : ℕ}
    {l m s : List Event} {u v : Event}
    (h : Tiling W X A K r l i (m++s))
    (block : RunOf Event.pos (3*H r) u v m) (gap : ∀ e ∈ s, v.pos+6*H r < e.pos)
    (near : ∃ e ∈ m, boundaryHit W r e) :
    ∃ k, TileStep W X A K r l i m s k := by
  sorry

end EditRadius
